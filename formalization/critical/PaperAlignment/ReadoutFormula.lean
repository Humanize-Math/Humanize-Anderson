import Critical.HeatSchedule

/-!
The expression (readout) in §14 at the dyadic scale N = 2^i.
The inverse in the displayed expression is the original resolvent.
The proof of its identification with the bounded implementation proves
invertibility at every node in the sum.
-/
noncomputable section
namespace Critical.Readout

open PAM4D FixedMass Finset Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

/-- W_j = D₀ − i j z d⁻² I. The multiplier D₀ is characterized by
`sandwich`, which uses the free correction and both half heat factors. -/
def paperW (r d z : ℝ) (hd : 0 < d) (h : 2*r^2 ≤ d^2) (j : ℕ) : Operator :=
  Dzero r d hd h - (((j:ℝ)*(z/d^2) : ℝ) : ℂ) • (Complex.I • (1:Operator))

/-- The real part of B_j in the constant Fourier mode. -/
def paperEntry (r : ℝ) (e : UnitTorusL2) (X W : Operator) : ℝ :=
  Real.exp (r^2) * (⟪e, (X * Ring.inverse (1 + W*X)) e⟫_ℂ).re

/-- In a zero-based sum the coefficient of node j+1 is (-1)^j choose(n,j+1). -/
def paperSum (n : ℕ) (βN K r : ℝ) (e : UnitTorusL2) (X : Operator)
    (W : ℕ → Operator) : ℝ :=
  -(βN^(1/4:ℝ)) * (K⁻¹)^2 *
    ((∑ j ∈ range n, (-1:ℝ)^j * (n.choose (j+1) : ℝ) *
      paperEntry r e X (W (j+1))) - K)

/-- The explicit observable, with a zero extension at the finitely many
scales at which the two heat radii have not yet separated.
`ReadoutHeat.X` symmetrizes the matrix on the ambient space. On Hermitian
kernels it equals the unsymmetrized heat sandwich by `ReadoutHeat.X_hermitian`. -/
def paperJ (n : ℕ) (b β ι N : ℝ) (x : Fourier) : ℝ :=
  let d := Real.exp (-β*N)
  let r := Real.exp (-b*N)
  let z := Real.exp (-ι*N)
  if h : 2*r^2 ≤ d^2 then
    paperSum n (β*N) (1 - Real.exp (-(d^2))) r zeroMode
      (ReadoutHeat.X r x) (paperW r d z (Real.exp_pos _) h)
  else 0

theorem Data.paper_inverse (p : Data) (x : Fourier) (j : ℕ) (hj : j ∈ range p.n) :
    IsUnit (1 + p.W (j+1) * p.X x) ∧
    p.X x * Ring.inverse (1 + p.W (j+1) * p.X x) = wood (p.D (j+1)) (p.X x) := by
  have hw := p.W_unit j hj
  exact wood_identity (Ring.mul_inverse_cancel _ hw) (Ring.inverse_mul_cancel _ hw)
    ((p.nodes (p.realX x)).unit j hj)

theorem Data.read_paperSum (p : Data) (x : Fourier) :
    p.read x = paperSum p.n p.b p.K p.r p.e (p.X x) p.W := by
  unfold read J extrapolate paperSum
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [omega_formula (Nat.succ_pos j), Nat.succ_sub_one, smul_eq_mul,
    paperEntry, (p.paper_inverse x j hj).2]
  rfl

theorem Schedule.eventually_paperJ {c : ℝ} (s : Schedule c) :
    ∀ᶠ i in atTop, (s.data i).read = paperJ s.n s.b s.β s.ι (scale i) := by
  filter_upwards [separated s.intermediate] with i hi
  funext x
  rw [Data.read_paperSum]
  have hr : s.r i = Real.exp (-s.b*scale i) := if_pos hi
  have hK : (s.data i).K = 1 - Real.exp (-((s.d i)^2)) :=
    heatData_K _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [hK]
  change paperSum s.n (s.β*scale i) _ (s.r i) zeroMode (ReadoutHeat.X (s.r i) x)
    (paperW (s.r i) (s.d i) (s.z i) (s.hd i) (s.sep i)) = _
  unfold paperJ
  dsimp only
  rw [dif_pos hi]
  have aux : ∀ (r : ℝ) (h : 2*r^2 ≤ (s.d i)^2), r = Real.exp (-s.b*scale i) →
      paperSum s.n (s.β*scale i) (1 - Real.exp (-((s.d i)^2))) r zeroMode
        (ReadoutHeat.X r x) (paperW r (s.d i) (s.z i) (s.hd i) h) =
      paperSum s.n (s.β*scale i) (1 - Real.exp (-((s.d i)^2))) (Real.exp (-s.b*scale i))
        zeroMode (ReadoutHeat.X (Real.exp (-s.b*scale i)) x)
        (paperW (Real.exp (-s.b*scale i)) (s.d i) (s.z i) (s.hd i) hi) := by
    rintro r h rfl
    rfl
  exact aux _ _ hr

end Critical.Readout
