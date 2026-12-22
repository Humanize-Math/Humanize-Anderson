import Critical.JointPeelResidual
import PaperAlignment.ShapeHighPeel
import PaperAlignment.ShapePatches

/-! Common constants in the decomposition of a point reading at
the last strictly earlier mesoscopic observation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance peelSegmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force Set

theorem segment_linear_cut (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    LowOrders a P j x (coupling a.i.strength a.i.ε) rates →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → Real.exp x = N^(-20:ℝ)*r →
      LinearCut a P j x r f D c := by
  obtain ⟨C,H,hC,hH,hh⟩ := segment_cut_bounds W φ χ m L B J
  obtain ⟨A,b,hA,hb,hk⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hL : 0 ≤ rates.L := zero_le_one.trans rates.large
  have hM : 0 ≤ rates.L*(2*Real.pi)^2/2 := by positivity
  obtain ⟨c,hc,h⟩ := Point.origin hC hH hM
  refine ⟨c,hc,?_⟩
  intro f D hf hD
  filter_upwards [hh,hk,h hA hb hD hf] with N hn hn' hd
  intro t₀ ht₀ a ha he j hj hs x hx ho r hr hr' hρ
  subst N
  obtain ⟨_,hv,hv'⟩ := hn' rfl he hj.le hx
  have hk := hv' (peeling x) (by unfold radiusTime; ring)
  obtain ⟨k⟩ := he.kernel hm hj hx hv hA hb hk
  obtain ⟨hw,hp⟩ := hn ht₀ rfl he hj hs hx
  have hvar := ho.variance he k
  intro z hz hz' u v hsep s hs' hs''
  rw [Point.Stationary.tail (he.stationary hm hj.le hx)]
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  exact hd k (segment φ χ t₀ ht₀) hr hr' hρ rfl hk (hw k) hvar hp hz hz' (v-u) (heq ▸ hsep) hs' hs''

namespace PointCut
private theorem segment_rate_mono {c d L z : ℝ} (h : d ≤ c) (hL : 0 < L) :
    2*Real.exp (-(c*L*z^2)) ≤ 2*Real.exp (-(d*L*z^2)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hL.le)
      (sq_nonneg _)))) (by norm_num)

theorem segment_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+|Real.log z|) →
    ∀ s : PointCut a j x, (supply P).real {ω | z/4 < |s.projection W (segment φ χ t₀ ht₀) u v ω|} ≤
      2*Real.exp (-(c*N*z^2)) := by
  obtain ⟨c,hc,h⟩ := segment_linear_cut W φ χ m L B J rates hm
  obtain ⟨d,hd,h'⟩ := Point.bare_tail
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro f D hf hD
  filter_upwards [h hf hD,eventually_ge_atTop (1:ℝ)] with N hn hl
  intro t₀ ht₀ a ha he j hj hs ho x hx z hz hz' u v hsep s
  subst N
  have hr := Real.exp_pos x
  have hu := exp_le a hx
  cases s with
  | initial _ =>
    exact (h' W (segment φ χ t₀ ht₀) a.i he.strength hr hu ((threshold hf hl).trans_le hz)
      (peeling x) rfl u v).trans (segment_rate_mono (min_le_right c d) a.i.length_pos)
  | mesh k hk h₀ h₁ =>
    have hb : priorSafe a P k := fun i hi => hs i (hi.trans hk)
    have ht : fineTime a x ∈ a.r.arc k := ⟨h₀,h₁.le⟩
    exact (hn ht₀ rfl he (hk.trans_le hj) hb ht (ho k hk _ ht) hr hu (fineTime_eq a x)
      hz hz' u v hsep (peeling x) rfl).trans (segment_rate_mono (min_le_left c d) a.i.length_pos)

theorem segment_mean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : MovingProbes m) {f D : ℝ} (hf : 0 < f) (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+|Real.log z|) →
    |∫ ω, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) ∂(supply P)| ≤ z/4 := by
  obtain ⟨C,b,hC,hb,hk⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨A,hA,hE⟩ := edges hb
  obtain ⟨H,hH,h⟩ := Point.mean_bound (μ := supply P)
  filter_upwards [hk,Point.eventual_weight hf (by positivity : 0 ≤ H*(1+C*A)) hD] with N hn hd
  intro t₀ ht₀ a ha he j hj x hx ho z hz hz' u v hsep
  subst N
  obtain ⟨hu,_,hk⟩ := hn rfl he hj hx
  obtain ⟨hv,hs⟩ := he.control_stationary hm hj hx
  have hg : coupling a.i.strength a.i.ε = a.i.strength/Real.sqrt a.i.length := rfl
  have h₀ : 0 ≤ coupling a.i.strength a.i.ε :=
    div_nonneg a.i.coupling_pos.le (Real.sqrt_nonneg _)
  have h₁ : coupling a.i.strength a.i.ε ≤ (2*Real.pi)/Real.sqrt a.i.length := by
    rw [hg]
    exact div_le_div_of_nonneg_right he.strength (Real.sqrt_nonneg _)
  have h₂ := hk (half_pos (peeling x)) (by unfold radiusTime; ring)
  refine le_trans ?_ (hd h₀ h₁ hz hz' (by positivity) hsep)
  exact h hu h₀ hC hA hE hv hs h₂ ho u v

private theorem segment_combine {f c d : ℝ} (hf : 0 < f) (hc : 0 < c) (hd : 0 < d) :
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

variable {j : ℕ} {x : ℝ}

theorem segment_peel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ {Z : ℝ}, Z ≤ 1 → ∀ s : PointCut a j x, s.Remainder W (segment φ χ t₀ ht₀) f Z D d →
    PeelPoints a P j x f Z D c := by
  obtain ⟨b,hb,h⟩ := segment_tail W φ χ m L B J rates hm
  refine ⟨min b d/2, half_pos (lt_min hb hd), ?_⟩
  intro f D hf hD
  filter_upwards [h hf hD,segment_mean W φ χ m L B J hm hf hD,segment_combine hf hb hd]
    with N hn hn' hr
  intro t₀ ht₀ a ha he j hj hs ho x hx h₁ Z hZ s h₂ z hz u v hsep
  subst N
  have hlin := hn ht₀ rfl he hj hs ho hx hz.1 (hz.2.trans hZ) u v hsep s
  have hav := hn' ht₀ rfl he hj hx h₁ hz.1 (hz.2.trans hZ) u v hsep
  have hrem := h₂ hz.1 hz.2 u v hsep
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hlin hrem).trans (hr hz.1)))
  intro ω hω
  change 3*z/4 < physicalRoughKernelEnvelope _ _ _ _ _ at hω
  rw [envelope hj hx he] at hω
  by_contra hn
  rw [mem_union,not_or] at hn
  have hli : |s.projection W (segment φ χ t₀ ht₀) u v ω| ≤ z/4 := le_of_not_gt hn.1
  have hre : |s.residual W (segment φ χ t₀ ht₀) u v ω| ≤ z/4 := le_of_not_gt hn.2
  let μ := ∫ ξ, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ξ) ∂(supply P)
  have hsum : Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) =
      s.residual W (segment φ χ t₀ ht₀) u v ω + s.projection W (segment φ χ t₀ ht₀) u v ω + μ := by
    unfold residual Point.linear centeredKernelStatistic μ
    simp only [Function.comp_apply]
    ring
  rw [hsum] at hω
  exact (not_le.mpr hω) ((abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add hre hli)) hav).trans_eq (by ring)))

end PointCut
end Critical.Shield.Method
end
