import Erdos36Lower.GridData
import Erdos36Lower.Quadratic

/-! Integer quadrature for 96 grid cells, each split into six equal subintervals. -/
namespace Erdos36Lower

def scale : ℤ := 100000000
def denom : ℤ := 2*scale^2*576^2

structure Mode where
  freq : ℕ
  k : ℤ
  c : ℤ
  s : ℤ
  deriving Repr

structure Bounds where
  elo : ℚ
  ehi : ℚ
  plo : ℚ
  phi : ℚ
  qlo : ℚ
  qhi : ℚ
  deriving Repr

structure Row where
  box : Bounds
  psi : Array ℤ
  cumulative : Array ℤ
  modes : List Mode
  k₀ : ℤ
  beta : ℤ
  slope : ℤ
  lam : ℤ
  floorC : ℤ
  δ : ℤ
  parts : Array ℤ
  totalI : ℤ
  deriving Repr

def node (p : Array ℤ) (i : ℕ) := p[i]?.getD 0

def interp (p : Array ℤ) (i : ℕ) : ℤ :=
  let j := i/6
  let s : ℤ := i%6
  (6-s)*node p j+s*node p (j+1)

def primitive (r : Row) (i : ℕ) : ℤ :=
  let j := i/6
  let s : ℤ := i%6
  36*node r.cumulative j + 12*s*node r.psi j + s^2*(node r.psi (j+1)-node r.psi j)

def trigRead (k : ℤ) : ℤ × ℤ := sampleAt (k%1152).toNat

def trigTerm (k c s : ℤ) : ℤ :=
  let v := trigRead k
  c*v.1+s*v.2-2*(|c|+|s|)

def kNode (r : Row) (i : ℕ) : ℤ :=
  let x : ℤ := 2*i
  2*scale*(576^2*r.k₀+r.beta*x^2) -
    scale*96*576*(interp r.psi (576+i) + interp r.psi (576-i)) +
    2*576^2*(r.modes.map (fun m => trigTerm (m.freq*(i:ℤ)) m.k 0)).sum

def fNode (r : Row) (i : ℕ) : ℤ :=
  let y : ℤ := 2*(i:ℤ)-576
  2*scale*96*(primitive r (1152-i)-primitive r (576-i)) +
    2*scale*(-2*r.beta*y^2 + 576*r.slope*y) +
    2*576^2*(r.modes.map (fun m => trigTerm (m.freq*((i:ℤ)-288)) m.c m.s)).sum

def curvatureK (r : Row) : ℤ :=
  2*scale*(|r.beta|+(r.modes.map (fun m => 2*(m.freq:ℤ)^2*|m.k|)).sum)

def curvatureF (r : Row) (i : ℕ) : ℤ :=
  let hi := 191-i/6
  let lo := 95-i/6
  let p := r.psi
  let q := 24*(node p (hi+1)-node p hi-node p (lo+1)+node p lo)-2*r.beta
  2*scale*(|q|+(r.modes.map (fun m => 2*(m.freq:ℤ)^2*(|m.c|+|m.s|))).sum)

def defect (r : Row) (i : ℕ) : ℤ :=
  let L := 2*scale*576^2*r.lam + curvatureF r i
  max 0 (L-fNode r i) + max 0 (L-fNode r (i+1))

def weight (r : Row) : ℤ :=
  ((List.range 192).map (fun j => max 0 (node r.psi j)+max 0 (node r.psi (j+1)))).sum

def prefixOK (r : Row) : Bool :=
  node r.cumulative 0 == 0 && (List.range 192).all (fun i =>
    node r.cumulative (i+1) == node r.cumulative i + node r.psi i + node r.psi (i+1))

def realUnit (x : ℤ) : ℚ := (x : ℚ)/100000000

def bestQuad (a b lo hi : ℚ) : ℚ :=
  quadFloor a b lo hi (max lo (min hi (b/(2*a))))

def modeFloor (box : Bounds) (m : Mode) : ℚ :=
  let a := -realUnit m.k
  bestQuad a (realUnit m.c) (if m.freq=2 then box.plo else -1)
    (if m.freq=2 then box.phi else 1) +
  bestQuad a (realUnit m.s) (if m.freq=2 then box.qlo else -1)
    (if m.freq=2 then box.qhi else 1)

def constantOK (r : Row) : Bool :=
  decide (realUnit r.floorC ≤ -realUnit r.k₀ +
    bestQuad (2*realUnit r.beta) (realUnit r.slope) r.box.elo r.box.ehi +
    (r.modes.map (modeFloor r.box)).sum)

def cellsOK (r : Row) (j : ℕ) : Bool :=
  (List.range 24).all (fun i => decide (curvatureK r-kNode r (24*j+i) ≤ r.δ)) &&
  decide (((List.range 24).map (fun i => defect r (24*j+i))).sum ≤ node r.parts j)

def dataOK (r : Row) : Bool :=
  constantOK r && prefixOK r &&
  decide (curvatureK r-kNode r 576 ≤ r.δ) &&
  decide (((List.range 24).map (node r.parts)).sum ≤ r.totalI) &&
  decide (0 < weight r ∧ 0 ≤ r.δ ∧
    100*96*(576*(2*scale*576^2*(r.floorC+r.lam)-r.δ)-r.totalI)*scale ≥
      38*weight r*576*denom)

def rowOK (r : Row) : Prop := dataOK r = true ∧ ∀ j : Fin 24, cellsOK r j = true

end Erdos36Lower
