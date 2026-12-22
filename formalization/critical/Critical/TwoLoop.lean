import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The two-loop coefficient, §9

Each momentum is the ordered pair of its integer coefficients in the
independent momenta p and l. Enumerate ordered stars and paths, treating
coincident zero end momenta with multiplicity. The Gaussian integration
step is separated from the finite count and the cancellation of logarithms.
-/

noncomputable section
namespace Critical.TwoLoop

abbrev Momentum := ℤ × ℤ
abbrev Slot := Momentum × Momentum
abbrev Config := ℕ → Slot

private def p : Momentum := (1, 0)
private def l : Momentum := (0, 1)
private def z : Momentum := (0, 0)
private def neg (x : Momentum) : Momentum := (-x.1, -x.2)
private def add (x y : Momentum) : Momentum := (x.1 + y.1, x.2 + y.2)

def configA : Config
  | 0 => (z, l)
  | 1 => (neg l, p)
  | 2 => (neg p, z)
  | _ => (z, z)

def configB : Config
  | 0 => (z, p)
  | 1 => (neg p, z)
  | 2 => (z, l)
  | _ => (neg l, z)

private def total (s : Slot) : Momentum := add s.1 s.2
private def ends (s : Slot) : List Momentum := [s.1, s.2]
private def labels : List ℕ := [0,1,2,3]

/-- For each center pick two distinct ordered leaves. The last leaf is forced. -/
def stars (c : Config) : List (Momentum × Momentum) :=
  labels.flatMap fun i =>
    (labels.erase i).flatMap fun j =>
      ((labels.erase i).erase j).map fun k =>
        (add (c i).1 (total (c j)), add (c i).2 (total (c k)))

/-- Unordered middle edge, ordered external leaves, and two independent
choices of the end participating at each middle slot. -/
def paths (c : Config) : List (Momentum × Momentum) :=
  labels.flatMap fun i =>
    (labels.filter (i < ·)).flatMap fun j =>
      let remaining := (labels.erase i).erase j
      remaining.flatMap fun k =>
        (remaining.erase k).flatMap fun h =>
          (ends (c i)).flatMap fun u =>
            (ends (c j)).map fun v =>
              (add u (total (c k)), add v (total (c h)))

theorem tree_count (c : Config) : (stars c).length = 24 ∧ (paths c).length = 48 := by
  constructor <;> rfl

/-- Classify by squared p and l coefficients. The last case detects coefficients
outside the claimed range, and two nonparallel momenta of mixed type. -/
inductive Column
  | zz | zl | zp | zr | lp | pp | ll | rr | lr | pr | invalid
  deriving DecidableEq

private def kind (x : Momentum) : ℕ × ℕ := (x.1.natAbs, x.2.natAbs)

def column (x y : Momentum) : Column :=
  match kind x, kind y with
  | (0,0), (0,0) => .zz
  | (0,0), (0,1) | (0,1), (0,0) => .zl
  | (0,0), (1,0) | (1,0), (0,0) => .zp
  | (0,0), (1,1) | (1,1), (0,0) => .zr
  | (1,0), (0,1) | (0,1), (1,0) => .lp
  | (1,0), (1,0) => .pp
  | (0,1), (0,1) => .ll
  | (1,1), (1,1) => if x.1*y.2 = x.2*y.1 then .rr else .invalid
  | (1,1), (0,1) | (0,1), (1,1) => .lr
  | (1,1), (1,0) | (1,0), (1,1) => .pr
  | _, _ => .invalid

structure Counts where
  zz : ℕ
  zl : ℕ
  zp : ℕ
  zr : ℕ
  lp : ℕ
  pp : ℕ
  ll : ℕ
  rr : ℕ
  lr : ℕ
  pr : ℕ
  invalid : ℕ
  deriving DecidableEq

private def bump (c : Column) (t : Counts) : Counts :=
  match c with
  | .zz => {t with zz := t.zz + 1}
  | .zl => {t with zl := t.zl + 1}
  | .zp => {t with zp := t.zp + 1}
  | .zr => {t with zr := t.zr + 1}
  | .lp => {t with lp := t.lp + 1}
  | .pp => {t with pp := t.pp + 1}
  | .ll => {t with ll := t.ll + 1}
  | .rr => {t with rr := t.rr + 1}
  | .lr => {t with lr := t.lr + 1}
  | .pr => {t with pr := t.pr + 1}
  | .invalid => {t with invalid := t.invalid + 1}

/-- Histogram in the order 00, 0L, 0P, 0R, LP, PP, LL, RR, LR, PR,
followed by the count of unclassified or nonparallel RR pairs. -/
def table (c : Config) : Counts :=
  (stars c ++ paths c).foldr (fun q t => bump (column q.1 q.2) t)
    ⟨0,0,0,0,0,0,0,0,0,0,0⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem table_A : table configA = ⟨3,6,6,6,6,5,5,7,14,14,0⟩ := by decide

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem table_B : table configB = ⟨4,8,8,0,8,2,2,8,16,16,0⟩ := by decide

def combine (A B : Counts) : Counts :=
  ⟨2*A.zz+B.zz, 2*A.zl+B.zl, 2*A.zp+B.zp, 2*A.zr+B.zr, 2*A.lp+B.lp,
   2*A.pp+B.pp, 2*A.ll+B.ll, 2*A.rr+B.rr, 2*A.lr+B.lr, 2*A.pr+B.pr,
   2*A.invalid+B.invalid⟩

theorem combined_table : combine (table configA) (table configB) =
    ⟨10,20,20,12,20,12,12,22,44,44,0⟩ := by
  rw [table_A, table_B]
  rfl

open Real

/-- Determinant of the two-momentum quadratic form before integrating the
source time. Only one diagonal coefficient carries an extra factor of v,
and the off-diagonal entry carries its square root. -/
theorem determinant (a b c d u w r : ℝ) :
    (1 + r^2 * (a^2*u + c^2*w)) * (1 + b^2*u + d^2*w) -
      (r * (a*b*u + c*d*w))^2 =
    (1 + b^2*u + d^2*w) + r^2 * (a^2*u + c^2*w + (a*d-b*c)^2*u*w) := by
  ring

/-- The factor occurring in the subsequent partial fraction calculation. -/
theorem denominator_square (a b c d u : ℝ) :
    (1+b^2*u) * (c^2+d^2+(a*d-b*c)^2*u) - d^2*(1+(a^2+b^2)*u) =
      (c + b*(b*c-a*d)*u)^2 := by
  ring

/-- Pair of mixed integrals LR and PR, parametrized by LR. -/
def mixedSum : ℝ := 3 * log 3 - 4 * log 2

def joinedValue (t : Counts) (lr pr : ℝ) : ℝ :=
  t.zz + t.zl*(1/2) + t.zp*log 2 + t.zr*log (3/2) +
  t.lp*(log 2/2) + t.pp*(3*log 3 - 4*log 2) +
  t.ll*(2*log 2 - log 3) + t.rr*(5/2*log 5 - 6*log 3 + 4*log 2) +
  t.lr*lr + t.pr*pr

/-- The total uses the computed histogram, retaining the two mixed
columns separately. The formula needs only the sum of their integrals. -/
def joined (i lr pr : ℝ) : ℝ :=
  i * joinedValue (combine (table configA) (table configB)) lr pr

private theorem log_three_halves : log (3/2) = log 3 - log 2 :=
  log_div (by norm_num) (by norm_num)

private theorem log_five_quarters : log (5/4) = log 5 - 2*log 2 := by
  rw [log_div (by norm_num) (by norm_num)]
  have he : log 4 = 2 * log 2 := by
    convert log_pow (2 : ℝ) 2 using 1
    norm_num
  rw [he]

theorem joined_eq (i lr pr : ℝ) (hmix : lr + pr = mixedSum) :
    joined i lr pr = i * (20 - 94*log 2 + 36*log 3 + 55*log 5) := by
  have hp : pr = mixedSum - lr := by rw [← hmix]; ring
  unfold joined
  rw [combined_table, hp]
  apply congrArg (fun x => i * x)
  norm_num [joinedValue, mixedSum, log_three_halves]
  ring

/-- [P^a X] for n = 3 and [P^a Y] for n = 2. The arguments e,k,j,e'
are the scalar integrals [P^a], [P^a k], [P^a J(·/2)], [P^(a+1)]. -/
def binaryPiece (i z n e k j e' : ℝ) : ℝ :=
  i*(2*(e-k)+n*j) - 2*(e-e')*z

/-- Two zero connectors and the six X and two Y contributions at P. -/
def binary (i z : ℝ) : ℝ :=
  2*binaryPiece i z 3 1 (log 2) (1-3*log (3/2)) (1/2) +
  6*binaryPiece i z 3 (1/2) (log (3/2)) (1/2-5/2*log (5/4)) (1/3) +
  2*binaryPiece i z 2 (1/2) (log (3/2)) (1/2-5/2*log (5/4)) (1/3)

theorem binary_eq (i z : ℝ) :
    binary i z = i * (29 - 4*log 2 - 34*log (3/2) - 55*log (5/4)) - 14/3*z := by
  unfold binary binaryPiece
  ring

/-- Mean term plus the normalization term. Here [xPk] = 1/2 − 1/3,
and [xP] = 1/4. -/
def meanTerm (i z : ℝ) : ℝ :=
  -(i * (12*(4*log 2+2) + 2*(4*log (3/2)+2*(1/2))) +
    2*z*(4*(1/2-1/3) + 2*(1/4)))

theorem meanTerm_eq (i z : ℝ) :
    meanTerm i z = i*(-26-48*log 2-8*log (3/2)) - 7/3*z := by
  unfold meanTerm
  ring

def third (i z lr pr : ℝ) : ℝ := binary i z + meanTerm i z + joined i lr pr

theorem third_eq (i z lr pr : ℝ) (hmix : lr + pr = mixedSum) :
    third i z lr pr = i*(23-6*log (3/2)) - 7*z := by
  unfold third
  rw [binary_eq, meanTerm_eq, joined_eq i lr pr hmix, log_three_halves, log_five_quarters]
  ring

/-- The mean projection, evaluated before combining the variance terms. -/
def alphaOne (i z : ℝ) : ℝ :=
  -(1/2) * (2*i*(i*(1-3*log (3/2)) - 2*(1-1/4)*z) +
    2*(-i)^2 - (8*i)*(-i))

theorem alphaOne_eq (i z : ℝ) :
    alphaOne i z = (-6+3*log (3/2))*i^2 + 3/2*i*z := by
  unfold alphaOne
  ring

def variance (i z lr pr : ℝ) : ℝ := 4*i*third i z lr pr + 8*alphaOne i z

theorem variance_eq (i z lr pr : ℝ) (hmix : lr + pr = mixedSum) :
    variance i z lr pr = 44*i^2 - 16*i*z := by
  unfold variance
  rw [third_eq i z lr pr hmix, alphaOne_eq]
  ring

/-- Normalized trace of the kinetic correction. -/
def kinetic (i z : ℝ) : ℝ :=
  -2*i*(i*(1-3/6)-2*z) + 2*i^2 + 4*(-i)*z - (8*i)*z

theorem kinetic_eq (i z : ℝ) : kinetic i z = i^2 - 8*i*z := by
  unfold kinetic
  ring

/-- Variance minus twice the kinetic projection is independent of Z. -/
theorem clock_numerator (i z lr pr : ℝ) (hmix : lr + pr = mixedSum) :
    variance i z lr pr - 2*kinetic i z = 42*i^2 := by
  rw [variance_eq i z lr pr hmix, kinetic_eq]
  ring

theorem clock_coefficient {i : ℝ} (hi : i ≠ 0) (z lr pr : ℝ) (hmix : lr + pr = mixedSum) :
    (variance i z lr pr - 2*kinetic i z) / (8*i)^2 = 21/32 := by
  rw [clock_numerator i z lr pr hmix]
  field_simp
  ring

end Critical.TwoLoop
