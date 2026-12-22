import PaperAlignment.AnchorHistory
import Critical.MaskKineticForm

/-! The coercive estimate on the actual bare operator is independent
of the matrix in the screening correction. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance commonPrescribedEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

theorem gradient_lower {G : KineticMatrix} (hG : matrixCube G (1/8))
    (v : Fin 4 → UnitTorusL2) :
    (1/2:ℝ)*(∑ j, ‖v j‖^2) ≤ gradientForm G v := by
  let H : KineticMatrix := (2:ℝ) • (1:KineticMatrix) - G
  have hh : matrixCube H (1/8) := by
    intro i j
    rw [show H i j - (1:KineticMatrix) i j = -(G i j - (1:KineticMatrix) i j) by
      simp only [H,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring,abs_neg]
    exact hG i j
  have he : gradientForm G v + gradientForm H v = 2*(∑ i, ‖v i‖^2) := by
    rw [gradientForm,gradientForm,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib,Finset.sum_eq_single i]
    · simp [H,inner_self_eq_norm_sq_to_K]
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
      ring
    · intro j _ hj
      simp [H,Matrix.one_apply_ne hj.symm]
    · simp
  linarith only [he,gradient_le hh v]

def gradientMass (u : UnitTorusDomain) := ∑ i, ‖unitDomainDerivative i u‖^2

theorem screened_gradient {Z : Type} [MeasurableSpace Z] (d : Modes.Sample Z)
    {G : KineticMatrix} (hG : matrixCube G (1/8)) (hp : d.ref.D = (matrixKinetic G hG).D)
    (a : HeatSymbol) (z : Z) {t : ℝ} (ht : 0 < t) (u : UnitTorusDomain) :
    gradientMass u ≤ 2*(Screen.level a (Screen.form (d.A z)) t u +
      ‖d.V z‖ * Screen.mass u) := by
  have hv : |(⟪d.V z (u:UnitTorusL2),(u:UnitTorusL2)⟫_ℂ).re| ≤ ‖d.V z‖*Screen.mass u := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [Screen.mass,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((d.V z).le_opNorm _) (norm_nonneg _)
  have he : Screen.form (d.A z) u = loc G hG (d.V z) u := by
    rw [Screen.form,d.apply,hp];rfl
  have hu : 0 ≤ Screen.mass u := sq_nonneg _
  rw [Screen.level,he,loc_eq,gradientMass]
  linarith only [(abs_le.mp hv).1,gradient_lower hG (fun i => unitDomainDerivative i u),
    hu,Screen.corr_pos a ht (u:UnitTorusL2)]

variable {β : ℝ} {L B N c x : ℝ} {i : Cutoff}

def energyPrice (q : Seed.Plan β) (L B : ℝ) :=
  q.setup.potential * (8*(L+B+1))*Real.exp 2

theorem micro_price (q : Seed.Plan β) (hL : 0 ≤ L) (hB : 0 < B) (i : Cutoff) :
    q.setup.potential / micro L B i ≤ energyPrice q L B / i.ε^2 := by
  have ht := Nat.floor_le i.length_pos.le
  have he : Real.exp (2*((⌊i.length⌋₊:ℝ)+1)) ≤ Real.exp 2 * Real.exp (2*i.length) := by
    rw [← Real.exp_add,Real.exp_le_exp];linarith only [ht]
  rw [micro,energyPrice,div_div_eq_mul_div,div_eq_mul_inv,← Real.exp_neg,neg_mul,neg_neg,
    ← mul_one_div _ (i.ε^2),inv_sq,mul_assoc _ (Real.exp 2)]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg q.setup.bound (by positivity))

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {G Gₐ : KineticMatrix} (hG : matrixCube G (1/8)) (hₐ : matrixCube Gₐ (1/8))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
  (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
  (start : Start φ (Seed.copy W 0) q.setup L B N i)
  (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)

include fit start hp hm

/-- Equation T:gradener, with radius measured in unscaled coordinates.
The same inequality applies to a cell by restricting the test domain. -/
theorem physical_gradient (x : ℝ) (z : Space Ω) (j : ℕ) (hj : j ≤ r.k)
    {ρ : ℝ} (hρ : 0 < ρ) (u : UnitTorusDomain) :
    let p := physical W φ m L B N i c x hG hₐ hn r
    ρ^2 * gradientMass u ≤ 2*(ρ^2 * Screen.level p.a (Screen.form ((p.pre j).A z)) (ρ^2) u +
      energyPrice q L B * (ρ/i.ε)^2 * Screen.mass u) := by
  intro p
  have he := (physical_symbols W φ m (c:=c) (x:=x) hG hₐ hn r j).1
  have hd := screened_gradient (p.pre j) hG he p.a z (sq_pos_of_pos hρ) u
  have hv := (physical_bound W φ m hG hₐ hn r fit start hp hm x z j hj).trans
    (micro_price q start.hl start.hb i)
  have h₀ : 0 ≤ Screen.mass u := sq_nonneg _
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg ρ)).trans ?_
  rw [mul_left_comm _ (2:ℝ),mul_add]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le_two
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv h₀) (sq_nonneg ρ)).trans_eq ?_
  rw [div_pow];ring

#print axioms physical_gradient
end Critical.Shield.Prescribed
