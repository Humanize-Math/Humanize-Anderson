import Critical.MaskResponseExtend
import Critical.MaskScores

/-! Local two-sided form estimates for both detection tests. All quantities
are dimensionless: η bounds the difference of the forms multiplied by t
on unit vectors supported in the chosen region. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

def FormError (A B : Hamiltonian) (t η : ℝ) (S : Set UnitTorus) : Prop :=
  ∀ u : UnitTorusDomain, Screen.Supported u S →
    t * |Screen.form A u - Screen.form B u| ≤ η * Screen.mass u

namespace FormError
variable {A B : Hamiltonian} {t η δ R : ℝ} {S : Set UnitTorus} {x : UnitTorus}
  (a : RealAxis.HeatSymbol) (h : FormError A B t η S)

include h in
theorem symm : FormError B A t η S := fun u hu => by
  rw [abs_sub_comm]; exact h u hu

include h in
theorem level (u : UnitTorusDomain) (hu : Screen.Supported u S) :
    t * |Screen.level a (Screen.form A) t u - Screen.level a (Screen.form B) t u| ≤
      η * Screen.mass u := by
  rw [Screen.level,Screen.level,add_sub_add_right_eq_sub]
  exact h u hu

private theorem infimum_le {I : Type} {f g : I → ℝ} (he : 0 ≤ η)
    (hb : BddBelow (Set.range f)) (h : ∀ i, |f i-g i| ≤ η) :
    (⨅ i, f i) - (⨅ i, g i) ≤ η := by
  by_cases hn : Nonempty I
  · letI := hn
    rw [sub_le_comm]
    apply le_ciInf
    intro i
    exact sub_le_comm.mp ((sub_le_sub_right (ciInf_le hb i) _).trans (abs_sub_le_iff.mp (h i)).1)
  · letI : IsEmpty I := not_nonempty_iff.mp hn
    simpa only [iInf,Set.range_eq_empty,sub_self] using he

theorem rayleigh (h : FormError A B t η (testing R x)) (ht : 0 < t) (he : 0 ≤ η)
    (ga : Screen.Lower a (Screen.form A) t δ) (gb : Screen.Lower a (Screen.form B) t δ) :
    |Screen.rayleigh a (Screen.form A) t (testing R x) -
      Screen.rayleigh a (Screen.form B) t (testing R x)| ≤ η := by
  let F (C : Hamiltonian) (p : Graph.Positive R) :=
    t * Screen.level a (Screen.form C) t (Graph.trial x p) / Screen.mass (Graph.trial x p)
  have bd (C : Hamiltonian) (hC : Screen.Lower a (Screen.form C) t δ) :
      BddBelow (Set.range (F C)) := by
    refine ⟨δ,Set.forall_mem_range.mpr fun p => ?_⟩
    have hp : 0 < Screen.mass (Graph.trial x p) := Graph.mass_test _ _
    apply (le_div_iff₀ hp).mpr
    exact le_trans (le_of_eq (by field_simp : δ * Screen.mass (Graph.trial x p) =
      t*(δ/t*Screen.mass (Graph.trial x p)))) (mul_le_mul_of_nonneg_left (hC _) ht.le)
  have hl (p : Graph.Positive R) : |F A p - F B p| ≤ η := by
    have hp : 0 < Screen.mass (Graph.trial x p) := Graph.mass_test _ _
    unfold F
    rw [← sub_div,abs_div,abs_of_pos hp,← mul_sub,abs_mul,abs_of_pos ht,div_le_iff₀ hp]
    exact h.level a _ (Graph.supported x p)
  rw [Graph.rayleigh_eq,Graph.rayleigh_eq]
  exact abs_sub_le_iff.mpr ⟨infimum_le he (bd A ga) hl,
    infimum_le he (bd B gb) (fun p => by rw [abs_sub_comm]; exact hl p)⟩

open Local

include h in
private theorem capped_error (p : UnitTorusL2) (ht : 0 < t) (hd : 0 < δ)
    (he : 0 ≤ η) (u : UnitTorusDomain) (hu : Screen.Supported u S) :
    |capped a A t δ p u - capped a B t δ p u| ≤ 16*η*‖p‖^2/δ^2 := by
  unfold capped
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
    ((abs_max_sub_max_le_abs _ _ _).trans ?_))
  · rw [sub_self,abs_zero]; positivity
  let v := contract (radius t δ p) u
  have hv : Screen.Supported v S := supported_smul hu _
  have hr : 0 ≤ radius t δ p := by unfold radius; positivity
  have hh := (h.level a v hv).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (contract_norm hr u) 2) he)
  rw [← sub_div,trial,trial,sub_sub_sub_cancel_left,abs_div,abs_of_pos ht,abs_sub_comm,
    div_le_iff₀ ht]
  apply le_of_mul_le_mul_left _ ht
  refine hh.trans_eq ?_
  unfold radius
  field_simp
  ring

include h in
private theorem extended_le (p : UnitTorusL2) (ht : 0 < t) (hd : 0 < δ) (he : 0 ≤ η) :
    extended a A t δ S p - extended a B t δ S p ≤ 16*η*‖p‖^2/δ^2 := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le (points_nonempty _ _ _ _ _ _)
  rintro _ ⟨u,hu,rfl⟩
  exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp
    (h.capped_error a p ht hd he u hu)).1).trans (add_le_add le_rfl (capped_le _ _ _ _ S p hu))

include h in
theorem read (p : UnitTorusL2) (ht : 0 < t) (hd : 0 < δ) (he : 0 ≤ η)
    (ga : Screen.Lower a (Screen.form A) t δ) (gb : Screen.Lower a (Screen.form B) t δ) :
    |reading a A t S p - reading a B t S p| ≤ 4*η*‖p‖^2/δ^2 := by
  have hd' : 0 < 2*δ := by positivity
  have h₁ : Screen.Lower a (Screen.form A) t (2*δ/2) := by simpa using ga
  have h₂ : Screen.Lower a (Screen.form B) t (2*δ/2) := by simpa using gb
  rw [← extended_eq S p ht hd' h₁,← extended_eq S p ht hd' h₂,
    show 4*η*‖p‖^2/δ^2 = 16*η*‖p‖^2/(2*δ)^2 by field_simp; ring]
  exact abs_sub_le_iff.mpr
    ⟨h.extended_le a p ht hd' he,h.symm.extended_le a p ht hd' he⟩

theorem score_bound {Z : Type} [MeasurableSpace Z] (p : Probes) (b : Sample Z) {u v : Z}
    (h : FormError (b.A u) (b.A v) t η (testing R x))
    (ht : 0 < t) (hd : 0 < δ) (he : 0 ≤ η)
    (ga : Screen.Lower a (Screen.form (b.A u)) t δ)
    (gb : Screen.Lower a (Screen.form (b.A v)) t δ)
    {K : ℝ} (hk : ∀ i, ‖p.p i x‖ ≤ K) :
    |p.run b a t R u x - p.run b a t R v x| ≤ 4*η*K^2/δ^2 := by
  apply score_stable
  intro i
  exact (h.read a (p.p i x) ht hd he ga gb).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hk i) 2) (by positivity)) (sq_nonneg _))

end FormError
end Critical.Shield
