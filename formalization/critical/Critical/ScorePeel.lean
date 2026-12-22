import Critical.ScoreConstants
import Critical.JointPeelResidual

/-! The projection term and the residual of a peeled test use
the same rate no matter how wide the fixed mass interval is. -/
noncomputable section
namespace Critical.Shield.Method.SelectionBounds
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source



open Alarm.Mass.Force Set PointCut
private theorem rate_mono {c d L z : ℝ} (h : d ≤ c) (hL : 0 < L) :
    2*Real.exp (-(c*L*z^2)) ≤ 2*Real.exp (-(d*L*z^2)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hL.le)
      (sq_nonneg _)))) (by norm_num)

theorem slot_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+|Real.log z|) →
    ∀ s : PointCut a j x, (supply P).real {ω | z/4 < |s.projection W φ u v ω|} ≤
      2*Real.exp (-(c*N*z^2)) := by
  obtain ⟨c,hc,h⟩ := SelectionBounds.linear_cut W φ m L B rates hm
  obtain ⟨d,hd,h'⟩ := Point.bare_tail
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro f D hf hD
  filter_upwards [h hf hD,eventually_ge_atTop (1:ℝ)] with N hn hl
  intro J a ha he j hj hs ho x hx z hz hz' u v hsep s
  subst N
  have hr := Real.exp_pos x
  have hu := exp_le a hx
  cases s with
  | initial _ =>
    exact (h' W φ a.i he.strength hr hu ((threshold hf hl).trans_le hz)
      (peeling x) rfl u v).trans (rate_mono (min_le_right c d) a.i.length_pos)
  | mesh k hk h₀ h₁ =>
    have hb : priorSafe a P k := fun i hi => hs i (hi.trans hk)
    have ht : fineTime a x ∈ a.r.arc k := ⟨h₀,h₁.le⟩
    exact (hn rfl he (hk.trans_le hj) hb ht (ho k hk _ ht) hr hu (fineTime_eq a x)
      hz hz' u v hsep (peeling x) rfl).trans (rate_mono (min_le_left c d) a.i.length_pos)


private theorem combine {f c d : ℝ} (hf : 0 < f) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ N in atTop, ∀ {z}, roughThreshold f N 4 ≤ z →
    2*Real.exp (-(c*N*z^2)) + 2*Real.exp (-(d*N*z^2)) ≤
      Real.exp (-(min c d/2*N*z^2)) := by
  let a := min c d
  have ha : 0 < a := lt_min hc hd
  let b := Real.sqrt (2*Real.log 4/a)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [eventually_roughThreshold_large_deviation_scale
    (div_pos hf hb) (by decide : 1 ≤ (4:ℕ)),eventually_ge_atTop (1:ℝ)] with N h hN
  intro z hz
  have hz' : roughThreshold (f/b) N 4 ≤ z/b := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hz hb.le)
    unfold roughThreshold
    ring
  have hh := h hz'
  rw [div_pow, ← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hb),one_mul,
    show b^2 = 2*Real.log 4/a from Real.sq_sqrt (by positivity),div_le_iff₀ ha] at hh
  have he : Real.log 4 ≤ a/2*N*z^2 := by linarith only [hh]
  have hs : 4 ≤ Real.exp (a/2*N*z^2) := (Real.log_le_iff_le_exp (by norm_num)).mp he
  have hpos := zero_lt_one.trans_le hN
  have hm {r : ℝ} (hr : a ≤ r) : 2*Real.exp (-(r*N*z^2)) ≤ 2*Real.exp (-(a*N*z^2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr hpos.le) (sq_nonneg _)))) (by norm_num)
  refine (add_le_add (hm (min_le_left c d)) (hm (min_le_right c d))).trans ?_
  calc
    _ = 4*Real.exp (-(a*N*z^2)) := by unfold a; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; unfold a; congr 1; ring


theorem common_peel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (J : ℝ), ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ {Z : ℝ}, Z ≤ 1 → ∀ s : PointCut a j x, s.Remainder W φ f Z D d →
    PeelPoints a P j x f Z D c := by
  obtain ⟨b,hb,h⟩ := slot_tail W φ m L B rates hm
  refine ⟨min b d/2, half_pos (lt_min hb hd), ?_⟩
  intro J f D hf hD
  filter_upwards [h hf hD,mean W φ m L B J hm hf hD,combine hf hb hd]
    with N hn hn' hr
  intro a ha he j hj hs ho x hx h₁ Z hZ s h₂ z hz u v hsep
  subst N
  have hlin := hn rfl he hj hs ho hx hz.1 (hz.2.trans hZ) u v hsep s
  have hav := hn' rfl he hj hx h₁ hz.1 (hz.2.trans hZ) u v hsep
  have hrem := h₂ hz.1 hz.2 u v hsep
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hlin hrem).trans (hr hz.1)))
  intro ω hω
  change 3*z/4 < physicalRoughKernelEnvelope _ _ _ _ _ at hω
  rw [envelope hj hx he] at hω
  by_contra hn
  rw [mem_union,not_or] at hn
  have hli : |s.projection W φ u v ω| ≤ z/4 := le_of_not_gt hn.1
  have hre : |s.residual W φ u v ω| ≤ z/4 := le_of_not_gt hn.2
  let μ := ∫ ξ, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ξ) ∂(supply P)
  have hsum : Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) =
      s.residual W φ u v ω + s.projection W φ u v ω + μ := by
    unfold PointCut.residual Point.linear centeredKernelStatistic μ
    simp only [Function.comp_apply]
    ring
  rw [hsum] at hω
  exact (not_le.mpr hω) ((abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hre hli)) hav).trans_eq (by ring)))


end Critical.Shield.Method.SelectionBounds
