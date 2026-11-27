from fractions import Fraction


class LinearProgramResult:

    def __init__(self, status, solution=None, objective=None, duals=None,
                 basis=None, farkas=None):
        self.status = status
        self.solution = solution
        self.objective = objective
        self.duals = duals
        self.basis = basis
        self.farkas = farkas
        self.matrix = None
        self.rhs = None
        self.costs = None
        self.variable_count = None

    def __repr__(self):
        return f'LinearProgramResult({self.status}, objective={self.objective})'


def run_simplex(tableau, basis, enterable_columns, cost_row, exact,
                max_iterations=200000):
    row_count = len(tableau)
    width = len(tableau[0])
    zero = Fraction(0) if exact else 0.0
    tolerance = zero if exact else 1e-9

    for _ in range(max_iterations):
        entering = -1
        if exact:
            for column in range(enterable_columns):
                if cost_row[column] < zero:
                    entering = column
                    break
        else:
            most_negative = -tolerance
            for column in range(enterable_columns):
                if cost_row[column] < most_negative:
                    most_negative = cost_row[column]
                    entering = column
        if entering < 0:
            return 'optimal'

        leaving = -1
        best_ratio = None
        for row in range(row_count):
            coefficient = tableau[row][entering]
            if coefficient > tolerance:
                ratio = tableau[row][-1] / coefficient
                if (best_ratio is None or ratio < best_ratio
                        or (ratio == best_ratio and basis[row] < basis[leaving])):
                    best_ratio = ratio
                    leaving = row
        if leaving < 0:
            return 'unbounded'

        pivot = tableau[leaving][entering]
        pivot_row = tableau[leaving]
        inverse = (Fraction(1) / pivot) if exact else (1.0 / pivot)
        for column in range(width):
            pivot_row[column] *= inverse
        for row in range(row_count):
            if row != leaving:
                factor = tableau[row][entering]
                if factor != zero:
                    target = tableau[row]
                    for column in range(width):
                        target[column] -= factor * pivot_row[column]
        factor = cost_row[entering]
        if factor != zero:
            for column in range(width):
                cost_row[column] -= factor * pivot_row[column]
        basis[leaving] = entering
    raise RuntimeError('simplex: iteration limit reached')


def solve_standard_form(matrix, rhs, costs, exact=True):
    number = Fraction if exact else float
    row_count = len(matrix)
    variable_count = len(costs)
    matrix = [[number(value) for value in row] for row in matrix]
    rhs = [number(value) for value in rhs]
    costs = [number(value) for value in costs]
    zero = number(0)
    one = number(1)
    for row in range(row_count):
        if rhs[row] < zero:
            matrix[row] = [-value for value in matrix[row]]
            rhs[row] = -rhs[row]

    width = variable_count + row_count + 1
    tableau = []
    for row in range(row_count):
        tableau_row = matrix[row] + [zero] * row_count + [rhs[row]]
        tableau_row[variable_count + row] = one
        tableau.append(tableau_row)
    basis = [variable_count + row for row in range(row_count)]

    phase_one_costs = [zero] * width
    for column in range(width):
        total = zero
        for row in range(row_count):
            total += tableau[row][column]
        phase_one_costs[column] = -total
    for row in range(row_count):
        phase_one_costs[variable_count + row] = zero
    status = run_simplex(tableau, basis, variable_count + row_count,
                         phase_one_costs, exact)
    assert status == 'optimal'
    phase_one_objective = -phase_one_costs[-1]
    tolerance = zero if exact else 1e-7
    if phase_one_objective > tolerance:
        artificial_costs = [one if index >= variable_count else zero
                            for index in basis]
        farkas = []
        for row in range(row_count):
            total = zero
            for other in range(row_count):
                total += artificial_costs[other] * tableau[other][variable_count + row]
            farkas.append(total)
        return LinearProgramResult('infeasible', farkas=farkas)

    for row in range(row_count):
        degenerate_artificial = basis[row] >= variable_count and (
            tableau[row][-1] == zero if exact else abs(tableau[row][-1]) <= 1e-9)
        if not degenerate_artificial:
            continue
        for column in range(variable_count):
            usable = (tableau[row][column] != zero if exact
                      else abs(tableau[row][column]) > 1e-9)
            if not usable:
                continue
            pivot = tableau[row][column]
            inverse = one / pivot
            for other_column in range(width):
                tableau[row][other_column] *= inverse
            for other_row in range(row_count):
                if other_row != row:
                    factor = tableau[other_row][column]
                    if factor != zero:
                        for other_column in range(width):
                            tableau[other_row][other_column] -= (
                                factor * tableau[row][other_column])
            basis[row] = column
            break

    phase_two_costs = list(costs) + [zero] * (row_count + 1)
    basic_costs = [costs[basis[row]] if basis[row] < variable_count else zero
                   for row in range(row_count)]
    for row in range(row_count):
        if basic_costs[row] != zero:
            tableau_row = tableau[row]
            factor = basic_costs[row]
            for column in range(width):
                phase_two_costs[column] -= factor * tableau_row[column]
    status = run_simplex(tableau, basis, variable_count, phase_two_costs, exact)
    if status == 'unbounded':
        return LinearProgramResult('unbounded')

    solution = [zero] * variable_count
    for row in range(row_count):
        if basis[row] < variable_count:
            solution[basis[row]] = tableau[row][-1]
    objective = sum(costs[column] * solution[column]
                    for column in range(variable_count))
    basic_costs = [costs[basis[row]] if basis[row] < variable_count else zero
                   for row in range(row_count)]
    duals = []
    for row in range(row_count):
        total = zero
        for other in range(row_count):
            total += basic_costs[other] * tableau[other][variable_count + row]
        duals.append(total)
    return LinearProgramResult('optimal', solution=solution, objective=objective,
                               duals=duals, basis=list(basis))


class LinearProgram:

    def __init__(self):
        self.variable_names = []
        self.objective_coefficients = []
        self.rows = []

    def add_variable(self, name, objective_coefficient=0):
        self.variable_names.append(name)
        self.objective_coefficients.append(objective_coefficient)
        return len(self.variable_names) - 1

    def add_constraint(self, coefficients, sense, rhs):
        assert sense in ('<=', '=', '>=')
        self.rows.append((dict(coefficients), sense, rhs))
        return len(self.rows) - 1

    def solve(self, exact=True):
        variable_count = len(self.variable_names)
        row_count = len(self.rows)
        slack_count = sum(1 for (_, sense, _) in self.rows if sense != '=')
        matrix = []
        rhs = []
        costs = list(self.objective_coefficients) + [0] * slack_count
        next_slack = 0
        for (coefficients, sense, row_rhs) in self.rows:
            row = [0] * (variable_count + slack_count)
            for variable, coefficient in coefficients.items():
                row[variable] = coefficient
            if sense == '<=':
                row[variable_count + next_slack] = 1
                next_slack += 1
            elif sense == '>=':
                row[variable_count + next_slack] = -1
                next_slack += 1
            matrix.append(row)
            rhs.append(row_rhs)
        result = solve_standard_form(matrix, rhs, costs, exact=exact)
        number = Fraction if exact else float
        if result.status == 'optimal':
            result.solution = result.solution[:variable_count]
            result.duals = [-result.duals[row] if number(rhs[row]) < number(0)
                            else result.duals[row] for row in range(row_count)]
        elif result.status == 'infeasible' and result.farkas is not None:
            result.farkas = [-result.farkas[row] if number(rhs[row]) < number(0)
                             else result.farkas[row] for row in range(row_count)]
        result.matrix = matrix
        result.rhs = rhs
        result.costs = costs
        result.variable_count = variable_count
        return result


def solve_linear_system(matrix, rhs):
    size = len(matrix)
    augmented = [row[:] + [rhs[index]] for index, row in enumerate(matrix)]
    for column in range(size):
        pivot_row = None
        for row in range(column, size):
            if augmented[row][column] != 0:
                pivot_row = row
                break
        if pivot_row is None:
            return None
        augmented[column], augmented[pivot_row] = (augmented[pivot_row],
                                                   augmented[column])
        pivot = augmented[column][column]
        augmented[column] = [value / pivot for value in augmented[column]]
        for row in range(size):
            if row != column and augmented[row][column] != 0:
                factor = augmented[row][column]
                augmented[row] = [augmented[row][k] - factor * augmented[column][k]
                                  for k in range(size + 1)]
    return [augmented[row][size] for row in range(size)]


def resolve_basis_exactly(matrix, rhs, costs, basis):
    row_count = len(matrix)
    variable_count = len(costs)
    matrix = [[Fraction(value) for value in row] for row in matrix]
    rhs = [Fraction(value) for value in rhs]
    costs = [Fraction(value) for value in costs]
    flipped = [False] * row_count
    for row in range(row_count):
        if rhs[row] < 0:
            matrix[row] = [-value for value in matrix[row]]
            rhs[row] = -rhs[row]
            flipped[row] = True

    basis_matrix = []
    for row in range(row_count):
        basis_row = []
        for position in range(row_count):
            column = basis[position]
            if column < variable_count:
                basis_row.append(matrix[row][column])
            else:
                basis_row.append(Fraction(1) if column - variable_count == row
                                 else Fraction(0))
        basis_matrix.append(basis_row)

    basic_values = solve_linear_system(basis_matrix, rhs)
    if basic_values is None or any(value < 0 for value in basic_values):
        return None
    for position in range(row_count):
        if basis[position] >= variable_count and basic_values[position] != 0:
            return None
    basic_costs = [costs[basis[position]] if basis[position] < variable_count
                   else Fraction(0) for position in range(row_count)]
    transposed = [[basis_matrix[row][position] for row in range(row_count)]
                  for position in range(row_count)]
    duals = solve_linear_system(transposed, basic_costs)
    if duals is None:
        return None
    for column in range(variable_count):
        reduced_cost = costs[column]
        for row in range(row_count):
            if matrix[row][column]:
                reduced_cost -= duals[row] * matrix[row][column]
        if reduced_cost < 0:
            return None
    solution = [Fraction(0)] * variable_count
    for position in range(row_count):
        if basis[position] < variable_count:
            solution[basis[position]] = basic_values[position]
    objective = sum(costs[column] * solution[column]
                    for column in range(variable_count) if solution[column])
    oriented_duals = [-duals[row] if flipped[row] else duals[row]
                      for row in range(row_count)]
    return {'solution': solution, 'objective': objective,
            'duals': oriented_duals}


def solve_covering_by_pricing(columns, demands, exact=True, seed_columns=250,
                              columns_per_round=250):
    row_indices = list(range(len(demands)))
    column_count = len(columns)
    active = list(range(min(seed_columns, column_count)))
    active_set = set(active)
    for row in row_indices:
        if not any(columns[column][row] for column in active):
            for column in range(column_count):
                if columns[column][row]:
                    active.append(column)
                    active_set.add(column)
                    break
    float_columns = [[float(value) for value in column] for column in columns]

    while True:
        program = LinearProgram()
        bin_counts = [program.add_variable(f'bins{index}', 1)
                      for index in range(len(active))]
        for row in row_indices:
            program.add_constraint(
                {bin_counts[position]: columns[active[position]][row]
                 for position in range(len(active))
                 if columns[active[position]][row]}, '>=', demands[row])
        result = program.solve(exact=False)
        assert result.status == 'optimal', result.status
        prices = [max(0.0, value) for value in result.duals]

        violated = []
        for column in range(column_count):
            if column in active_set:
                continue
            entries = float_columns[column]
            value = 0.0
            for row in row_indices:
                if entries[row]:
                    value += prices[row] * entries[row]
            if value > 1 + 1e-9:
                violated.append((value, column))

        if not violated:
            if not exact:
                primal = [(active[position], result.solution[position])
                          for position in range(len(active))
                          if result.solution[position] > 1e-12]
                return result.objective, result.duals, primal
            exact_result = resolve_basis_exactly(result.matrix, result.rhs,
                                                 result.costs, result.basis)
            if exact_result is None:
                exact_program = LinearProgram()
                exact_bins = [exact_program.add_variable(f'bins{index}', 1)
                              for index in range(len(active))]
                for row in row_indices:
                    exact_program.add_constraint(
                        {exact_bins[position]: columns[active[position]][row]
                         for position in range(len(active))
                         if columns[active[position]][row]},
                        '>=', demands[row])
                exact_solved = exact_program.solve(exact=True)
                assert exact_solved.status == 'optimal'
                exact_result = {'objective': exact_solved.objective,
                                'duals': exact_solved.duals,
                                'solution': exact_solved.solution}
            exact_prices = exact_result['duals']
            first_violated = None
            for column in range(column_count):
                value = Fraction(0)
                entries = columns[column]
                for row in row_indices:
                    if entries[row]:
                        value += exact_prices[row] * entries[row]
                if value > 1:
                    first_violated = column
                    break
            if first_violated is None:
                primal = [(active[position], exact_result['solution'][position])
                          for position in range(len(active))
                          if exact_result['solution'][position] != 0]
                return exact_result['objective'], exact_prices, primal
            violated = [(2.0, first_violated)]

        violated.sort(reverse=True)
        for _, column in violated[:columns_per_round]:
            active.append(column)
            active_set.add(column)
