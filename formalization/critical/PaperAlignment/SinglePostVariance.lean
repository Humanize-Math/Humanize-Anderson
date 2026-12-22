import PaperAlignment.SinglePost
import PaperAlignment.PrefixChargeFaces
import Critical.JointPointMass

/-! Part II, §19. Keep the matched zero-frequency variance below C/N
through the last decision, without assuming a cap beyond that decision. -/
noncomputable section
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance singlePostVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open Alarm.Mass.Force
variable {A H : ℝ}

theorem Tilt.Data.post_variance (h : Tilt.Data W φ m L B J A rates e H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ {a : Course (Space Ω) m},
      a.i.length = n → a.i.length = a.N → Half.Domain W φ m L B J A a →
      prefixVariance P a a.r.k (a.r.logPoint a.r.k) ≤ C/n := by
  obtain ⟨g⟩ := h.bounds.family
  obtain ⟨C,γ,hC,hγ,hk⟩ := AdmissibleRecord.course_kernel
    (W := W) (φ := φ) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have he := Half.range h.peel h.seeds h.close h.high
  have hL : 0 < rates.L := zero_lt_one.trans_le rates.large
  refine ⟨rates.L*(2*Real.pi)^2/2 + 1,by positivity,?_⟩
  filter_upwards [hk,h.last,he.estimates 1 zero_lt_one,
    post_variance_cost W φ m (L+1) B g.profiles,eventually_ge_atTop (1:ℝ)]
    with n hk' hl he' hj hn
  intro a ha hN hh
  subst n
  have ho := hh.admissible hN h.close
  have hprior := (hl rfl hh).1
  let i := a.r.k - 1
  have hi : i+1 = a.r.k := Nat.sub_add_cancel ho.steps
  have hi' : i < a.r.k := hi.le
  have hi₀ : priorSafe a P i := fun j hj => hprior j (hj.trans hi')
  have hi₁ : priorSafe a P (i+1) := hi.symm ▸ hprior
  have hs := (he' a rfl hh i hi' hi₀ _ (a.r.arc_right i)).1
  obtain ⟨_,hm,h₁⟩ := hk' rfl ho hi'.le (a.r.arc_right i)
  obtain ⟨k⟩ := ho.kernel g.moving hi' (a.r.arc_right i) hm hC hγ
    (h₁ (peeling _) (by unfold radiusTime; ring))
  have hv : prefixVariance P a i (a.r.logPoint (i+1)) ≤
      (rates.L*(2*Real.pi)^2/2)/a.i.length := hs.variance ho k
  have hj' := hj a rfl ho.origin i hi' hi₁
  dsimp only at hj'
  rw [hi] at hj' hv
  rw [add_div,one_div]
  have hl' := mul_le_of_le_one_right (inv_nonneg.mpr a.i.length_pos.le) (tiny_small hn)
  linarith only [hv,((le_abs_self _).trans hj').trans hl']

end Critical.Shield.Method
