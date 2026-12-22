import Critical.SpatialKernelFree
import Critical.AlarmMaskCompact

/-! Strong convergence in a moving window, including images under a
screen at any positive limiting ratio of the two squared radii. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 360000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

def ApproxLift (b : ℕ → Window) (V : ℕ → UnitTorusL2) (f : EuclideanRealL2) : Prop :=
  Tendsto (fun n => V n - (b n).view.adjoint f) atTop (𝓝 0)

namespace ApproxLift
variable {b : ℕ → Window} {V U : ℕ → UnitTorusL2} {g : EuclideanRealL2}

theorem of_view (hr : ∀ n, unitTorusL2Conjugation (V n) = V n)
    (h : Tendsto (fun n => (b n).view (V n)) atTop (𝓝 f)) : ApproxLift b V f := by
  rw [ApproxLift,tendsto_zero_iff_norm_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  have he := @chart_exact (b n).z (b n).L ⟨(b n).lpos⟩ (V n) (hr n)
  change (b n).view.adjoint ((b n).view (V n)) = V n at he
  have hm := (b n).lift_norm ((b n).view (V n) - f)
  rw [map_sub,he] at hm
  exact hm

theorem congr (h : ApproxLift b V f) (he : Tendsto (fun n => U n-V n) atTop (𝓝 0)) :
    ApproxLift b U f := by
  simpa only [ApproxLift,sub_add_sub_cancel,zero_add] using
    he.add (show Tendsto _ _ _ from h)

theorem sub (h : ApproxLift b V f) (e : ApproxLift b U g) :
    ApproxLift b (fun n => V n - U n) (f - g) := by
  unfold ApproxLift at *
  have ht := h.sub e
  rw [sub_zero] at ht
  exact ht.congr' (.of_forall fun n => by simp only [map_sub]; abel)

theorem add (h : ApproxLift b V f) (e : ApproxLift b U g) :
    ApproxLift b (fun n => V n + U n) (f + g) := by
  unfold ApproxLift at *
  have ht := h.add e
  rw [add_zero] at ht
  exact ht.congr' (.of_forall fun n => by simp only [map_add]; abel)

theorem bound (h : ApproxLift b V f) : ∀ᶠ n in atTop, ‖V n‖ ≤ 1 + ‖f‖ := by
  unfold ApproxLift at h
  filter_upwards [Metric.tendsto_nhds.mp h _ zero_lt_one] with n hn
  rw [dist_zero_right] at hn
  have hx := norm_add_le (V n - (b n).view.adjoint f) ((b n).view.adjoint f)
  rw [sub_add_cancel] at hx
  exact hx.trans (add_le_add hn.le ((b n).lift_norm f))

theorem view (h : ApproxLift b V f) (hp : Tendsto (fun n => (b n).L) atTop atTop) :
    Tendsto (fun n => (b n).view (V n)) atTop (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f (by positivity : 0 < ε/3)
  rw [dist_eq_norm] at hk
  unfold ApproxLift at h
  filter_upwards [Metric.tendsto_nhds.mp h _ (by positivity : 0 < ε/3),
    eventually_support_subset_rareCenteredOpenCell hp k] with n hn hm
  rw [dist_zero_right] at hn
  obtain ⟨q,hq,he,_⟩ := (b n).probe k hm
  rw [hq] at he
  let T := (b n).view.adjoint
  have ht (x : UnitTorusL2) : ‖(b n).view x‖ ≤ ‖x‖ :=
    @chart_le (b n).z (b n).L ⟨(b n).lpos⟩ _
  have hx : (b n).view (V n)-f =
      (b n).view (V n-T f) + (b n).view (T (f-k.asLp)) - (f-k.asLp) := by
    unfold T
    simp only [map_sub,he]
    abel
  rw [dist_eq_norm,hx]
  refine (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  have h₁ := (ht _).trans_lt hn
  have h₂ := (ht _).trans_lt (((b n).lift_norm _).trans_lt hk)
  unfold T
  linarith only [h₁,h₂,hk]

theorem scaled_bound (a : HeatSymbol) (hs : 0 < s) (ht : 0 < t) (hst : t ≤ 4*s)
    (u : UnitTorusL2) : ‖t • Screen.corr a s u‖ ≤ 4*‖u‖ := by
  have hℓ (x : ℝ) : ‖a.L x‖ ≤ (RealAxis.HeatSymbol.time x)⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have hh : ‖Screen.corr a s‖ ≤ s⁻¹ := by
    simpa only [Screen.corr,RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr hs),
      Real.sq_sqrt hs.le] using hℓ (-Real.log (Real.sqrt s))
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left ((Screen.corr a s).le_of_opNorm_le hh u) ht.le).trans ?_
  rw [← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hst) (norm_nonneg _)

theorem scaled (h : ApproxLift b V f) (hper : Tendsto (fun n => (b n).L) atTop atTop)
    {G : ℕ → KineticMatrix} (hG : ∀ n, matrixCube (G n) (1/8))
    (hg : Tendsto G atTop (𝓝 1)) (ha : ∀ n, (b n).a = matrixHeat (G n) (hG n))
    {S : ℕ → ℝ} (hs : ∀ n, 0 < S n) (hl : ∀ n, (b n).t ≤ 4*S n)
    (hσ : 0 < τ) (ht : Tendsto (fun n => S n/(b n).t) atTop (𝓝 τ)) :
    ApproxLift b (fun n => (b n).t • Screen.corr (b n).a (S n) (V n))
      (rareEuclideanCorrection hσ f) := by
  let T := rareEuclideanCorrection hσ
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < 5 + ‖T‖ := by positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f
    (div_pos (by positivity : 0 < ε/10) hd)
  rw [dist_eq_norm,lt_div_iff₀ hd] at hk
  unfold ApproxLift at h
  filter_upwards [Metric.tendsto_nhds.mp h _ (by positivity : 0 < ε/10),
    Metric.tendsto_nhds.mp (Window.scaled_strong hper hG hg ha hs hσ ht k) _
      (by positivity : 0 < ε/10)] with n hn hx
  rw [dist_zero_right] at hn hx ⊢
  let C := (b n).view.adjoint
  let Q u := (b n).t • Screen.corr (b n).a (S n) u
  have he : Q (V n) - C (T f) = Q (V n-C f) + Q (C (f-k.asLp)) +
      (Q (C k.asLp) - C (T k.asLp)) - C (T (f-k.asLp)) := by
    unfold Q
    simp only [map_sub,smul_sub]
    abel
  have h₁ := (scaled_bound (b n).a (hs n) (b n).pos (hl n) (V n-C f)).trans_lt
    (mul_lt_mul_of_pos_left hn (by norm_num : (0:ℝ) < 4))
  have h₂ := (scaled_bound (b n).a (hs n) (b n).pos (hl n) (C (f-k.asLp))).trans
    (mul_le_mul_of_nonneg_left ((b n).lift_norm _) (by norm_num))
  have h₃ := ((b n).lift_norm (T (f-k.asLp))).trans (T.le_opNorm _)
  rw [he]
  refine (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans_lt ?_
  unfold Q C T at *
  linarith only [hx,h₁,h₂,h₃,hk,hε,norm_nonneg (f-k.asLp)]

end ApproxLift

end Critical.Shield.Spatial
