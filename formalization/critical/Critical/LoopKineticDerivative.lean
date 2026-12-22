import Critical.LoopKineticTerms
import Critical.LoopInitialSeries

/-! Termwise differentiation in an arbitrary matrix direction on
the open part of the ellipticity cube. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

variable (m : UnitTorusMollifier)

theorem identity_cube : matrixCube 1 (1/8) := fun i j => by simp

theorem cube (hQ : matrixCube Q (1/16)) : matrixCube Q (1/8) :=
  fun i j => (hQ i j).trans (by norm_num)

theorem cube_step (hQ : matrixCube Q (1/16)) (hr : 0 ≤ R) (hH : ∀ i j, |H i j| ≤ R) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (-r) r, matrixCube (Q+t • H) (1/8) := by
  let r := 1/16/(R+1)
  have hp : 0 < r := by unfold r;positivity
  refine ⟨r,hp,?_⟩
  intro t ht i j
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add (hQ i j) ?_).trans
    (by norm_num : (1:ℝ)/16+1/16 ≤ 1/8))
  rw [abs_mul]
  have hh : |t| ≤ r := (abs_lt.mpr ht).le
  exact (mul_le_mul hh ((hH i j).trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg _) hp.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem kinetic_derivatives (ht : 0 < τ) (hQ : matrixCube Q (1/16)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (hi : Summable (first m ε τ 1))
    (hz : Summable (lattice m ε τ 1)) (hi' : Summable (first m ε τ Q))
    (hz' : Summable (lattice m ε τ Q)) :
    HasDerivAt (fun t : ℝ => sumI m ε τ (Q+t • H)) (mass m ε τ Q H) 0 ∧
    HasDerivAt (fun t : ℝ => sumZ m ε τ (Q+t • H)) (variance m ε τ Q H) 0 := by
  obtain ⟨r,hp,h⟩ := cube_step hQ hr hH
  have he : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hp,hp⟩
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun k t => first m ε τ (Q+t • H) k) (g' := fun k t => firstTerm m ε τ (Q+t • H) H k)
    (hi.mul_left (16*R)) isOpen_Ioo isPreconnected_Ioo
    (fun k t hh => first_at m ε τ t Q H k (h t hh))
    (fun k t hh => (Real.norm_eq_abs _).trans_le (first_le_unit m ht (h t hh) hr hH _ _))
    he (by simpa only [zero_smul,add_zero] using hi') he
  have hd' := hasDerivAt_tsum_of_isPreconnected
    (g := fun k t => lattice m ε τ (Q+t • H) k)
    (g' := fun k t => secondTerm m ε τ (Q+t • H) H k)
    (hz.mul_left (64*R)) isOpen_Ioo isPreconnected_Ioo
    (fun k t hh => second_at m ε τ t Q H k (h t hh))
    (fun k t hh => (Real.norm_eq_abs _).trans_le (second_le_unit m ht (h t hh) hr hH _ _))
    he (by simpa only [zero_smul,add_zero] using hz') he
  simp only [zero_smul,add_zero] at hd hd'
  exact ⟨hd,hd'⟩

theorem estimate {ι : Type*} {f g : ι → ℝ} {a : ℝ} (h : HasSum f a)
    (hle : ∀ i, |g i| ≤ f i) :
    HasSum g (∑' i, g i) ∧ |∑' i, g i| ≤ a := by
  have hi := Summable.of_norm_bounded _ h.summable
    (fun i => (Real.norm_eq_abs _).trans_le (hle i))
  refine ⟨hi.hasSum,abs_le.mpr ⟨?_,?_⟩⟩
  · exact hasSum_le (fun i => (abs_le.mp (hle i)).1) h.neg hi.hasSum
  exact hasSum_le (fun i => (abs_le.mp (hle i)).2) hi.hasSum h

theorem first_sum (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (hi : Summable (first m ε τ Q)) :
    HasSum (firstTerm m ε τ Q H) (mass m ε τ Q H) ∧
    |mass m ε τ Q H| ≤ 8*R*sumI m ε τ Q :=
  estimate (hi.hasSum.mul_left (8*R)) (first_le_self m ht hQ hr hH _)

theorem second_sum (ht : 0 < τ) (hQ : matrixCube Q (1/8)) (hr : 0 ≤ R)
    (hH : ∀ i j, |H i j| ≤ R) (hz : Summable (lattice m ε τ Q)) :
    HasSum (secondTerm m ε τ Q H) (variance m ε τ Q H) ∧
    |variance m ε τ Q H| ≤ 16*R*sumZ m ε τ Q :=
  estimate (hz.hasSum.mul_left (16*R)) (second_le_self m ht hQ hr hH _)

end Critical.TwoLoop.Return.Kinetic
