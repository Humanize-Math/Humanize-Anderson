import Critical.MaskResponseLine
import Critical.MaskResponseMeasurable
import Critical.LocalMask
import Critical.LocalUpperForm
import Critical.LocalUpperSwitch

/-!
# The fixed-mask decision on all histories

The capped variational tests give the same reading on the gapped region.
Off this region the form of the pre-insertion sample is still bounded
below for each history, so both parts of the decision remain Lipschitz.
-/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 580000

theorem AgreeOn.extended {A B : Hamiltonian} {x : UnitTorus} {R : ℝ} (h : AgreeOn A B x R)
    (a : RealAxis.HeatSymbol) (t δ : ℝ) (p : UnitTorusL2) :
    Local.extended a A t δ (testing R x) p = Local.extended a B t δ (testing R x) p := by
  have he (u) (hu : Screen.Supported u (testing R x)) :
      Local.capped a A t δ p u = Local.capped a B t δ p u := by
    have hv : Screen.Supported (Local.contract (Local.radius t δ p) u) (testing R x) :=
      Local.supported_smul hu _
    rw [Local.capped,Local.capped,Local.trial,Local.trial,h.level a t _ hv]
  unfold Local.extended
  congr 1
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,he u hu⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,(he u hu).symm⟩

variable {Z : Type} [MeasurableSpace Z] (p : Probes) (b : Sample Z)
  (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t)

include ht in
theorem rayleigh_difference (r : ℝ) (u v : Z) (x : UnitTorus) :
    |Screen.rayleigh a (Screen.form (b.A u)) t (testing r x) -
      Screen.rayleigh a (Screen.form (b.A v)) t (testing r x)| ≤ t * ‖b.V u - b.V v‖ := by
  let M := max ‖b.V u‖ ‖b.V v‖
  have low (z : Z) (h : ‖b.V z‖ ≤ M) :
      Screen.Lower a (Screen.form (b.A z)) t (-M*t) := by
    intro w
    rw [mul_div_cancel_right₀ _ ht.ne']
    exact (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _)).trans (Graph.lower b a ht z w)
  have he : FormError (b.A u) (b.A v) t (t*‖b.V u-b.V v‖) (testing r x) := by
    intro w _
    have hw := Local.quad_bound (b.V u-b.V v) (w : UnitTorusL2)
    rw [Local.quad,ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re] at hw
    rw [Screen.form,Screen.form,b.apply,b.apply,inner_add_left,inner_add_left,
      Complex.add_re,Complex.add_re,add_sub_add_left_eq_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw ht.le
  exact he.rayleigh a ht (by positivity) (low u (le_max_left _ _)) (low v (le_max_right _ _))

def Probes.cappedRun (t δ R : ℝ) (u : Z) (x : UnitTorus) :=
  score (fun i => Local.extended a (b.A u) t δ (testing R x) (p.p i x))

def Probes.cappedChoice (δ r R H d : ℝ) : Choice Z where
  F u x := decision H d (p.cappedRun b a t δ R u x)
    (Screen.rayleigh a (Screen.form (b.A u)) t (testing r x))
  measurable := by
    have hm : Measurable (Function.uncurry (p.cappedRun b a t δ R)) :=
      score_smooth.continuous.measurable.comp
        (measurable_pi_lambda _ fun i => Local.extended_measurable b a t δ R _ (p.measurable i))
    have hu := (first_smooth H).continuous.measurable.comp hm
    have hv := (second_smooth d).continuous.measurable.comp (rayleigh_measurable b a ht r)
    exact hu.add ((measurable_const.sub hu).mul hv)
  range _ _ := decision_range _ _ _ _

theorem Probes.cappedChoice_eq {δ : ℝ} (hδ : 0 < δ) (r R H d : ℝ) (u : Z)
    (hg : Screen.Lower a (Screen.form (b.A u)) t (δ/2)) (x : UnitTorus) :
    (p.cappedChoice b a ht δ r R H d).F u x = (p.choice b a ht r R H d).F u x := by
  have he : p.cappedRun b a t δ R u x = p.run b a t R u x := by
    unfold cappedRun run
    congr 1
    funext i
    exact Local.extended_eq _ _ ht hδ hg
  simp only [cappedChoice,choice,he]

theorem Probes.cappedChoice_local (δ r R H d : ℝ) {u v : Z} {x : UnitTorus}
    (h : AgreeOn (b.A u) (b.A v) x (max r R)) :
    (p.cappedChoice b a ht δ r R H d).F u x = (p.cappedChoice b a ht δ r R H d).F v x := by
  have he : p.cappedRun b a t δ R u x = p.cappedRun b a t δ R v x := by
    unfold cappedRun
    congr 1
    funext i
    exact (h.mono (le_max_right _ _)).extended a t δ _
  simp only [cappedChoice,he,(h.mono (le_max_left _ _)).rayleigh a t]

def responseCost (L H d δ : ℝ) := (L/H+L/d)*(1+16/δ^2)

theorem responseCost_nonneg {L H d δ : ℝ} (hl : 0 ≤ L) (hH : 0 < H) (hd : 0 < d) :
    0 ≤ responseCost L H d δ := by
  unfold responseCost
  positivity

theorem Probes.cappedChoice_difference {L H d δ : ℝ} (hs : Switch L) (hl : 0 ≤ L)
    (hH : 0 < H) (hd : 0 < d) (hδ : 0 < δ) (r R : ℝ) (u v : Z) (x : UnitTorus)
    (hp : ∀ i, ‖p.p i x‖ ≤ 1) :
    |(p.cappedChoice b a ht δ r R H d).F u x - (p.cappedChoice b a ht δ r R H d).F v x| ≤
      responseCost L H d δ * t * ‖b.V u - b.V v‖ := by
  let E := (1+16/δ^2)*(t*‖b.V u - b.V v‖)
  have he : t*‖b.V u - b.V v‖ ≤ E :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  have hr : |p.cappedRun b a t δ R u x - p.cappedRun b a t δ R v x| ≤ E := by
    apply score_stable
    intro i
    have hq : ‖p.p i x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hp i)
    refine (Local.extended_diff (testing R x) (p.p i x) a b.ref.D ht hδ (b.V u) (b.V v)).trans ?_
    calc
      _ ≤ 16*t/δ^2*‖b.V u-b.V v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_of_le_one_right (by positivity) hq
      _ = 16/δ^2*(t*‖b.V u-b.V v‖) := by ring
      _ ≤ E := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact (hs.decision_bound hl hH hd hr ((rayleigh_difference b a ht r u v x).trans he)).trans_eq
    (by unfold responseCost E; ring)

end Critical.Shield
