import Critical.JointPeelResidual
import PaperAlignment.ShapeHighPeel
import PaperAlignment.ShapePatches

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeRoutePeelRangeN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace AdmissibleRecord

theorem routed_kernel (q : Plan β) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {J : ℝ} {φ : UnitTorusMollifier} {m : Method q.setup} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j →
      Real.exp x ≤ 1 ∧ (∀ f, Measurable fun z => courseField a j x z f) ∧
      ∀ {t : ℝ} (ht : 0 < t), t = α*(Real.exp x)^2 →
      ∀ z, KernelCost ht (Real.exp x) C γ (courseField a j x z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Mass.kernel_exponential hα q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,γ,hc,hγ,?_⟩
  filter_upwards [small_sections q.setup.beta] with N hN
  intro J φ m a ha he j hj x hx
  obtain ⟨M,p,r,d,ht,hp,hd,_,_,_,he⟩ := he
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hj' : j ≤ r.k := by rw [he] at hj; exact hj
  have hx' : x ∈ r.arc j := by rw [he] at hx; exact hx
  have hM : M = N := by
    rw [← ha,he]
    exact p.size.length.symm
  let u := r.onArc hj' hx'
  let y := m.tapeContact W φ q p r d ht hp hd u j
  let T := m.data W φ p.i r j
  have hh : y.field ∘ T = courseField a j x := by
    subst a
    have h₀ := funext fun z => m.read_field W φ q p r d ht hp hd u z ξ
    change y.field ∘ T = courseField _ j (- -x) at h₀
    rw [neg_neg] at h₀
    exact h₀
  have hS : y.S = (Real.exp x)^2 := by
    change (Real.exp (- -x))^2 = _
    rw [neg_neg]
  have hw := Real.exp_pos x
  have hs : Real.sqrt y.S = Real.exp x := by rw [hS,Real.sqrt_sq hw.le]
  have h₀ : y.S ≤ Real.exp (-2*β*N) := by rw [← hM]; exact u.short
  obtain ⟨hu,hπ⟩ := hN _ h₀
  rw [hs] at hu hπ
  rw [← hh]
  refine ⟨hu, fun f => (y.field_meas f).comp (m.data_measurable W φ p.i r j),?_⟩
  intro t htime H z v v'
  have htime' : 4*t ≤ 1 := by
    rw [H]
    have h₁ := mul_le_mul hα' (pow_le_one₀ hw.le hu (n := 2)) (sq_nonneg _) (by norm_num)
    linarith only [h₁]
  let hG := matrixCube_of_upper p.symm p.cube
  let b := y.medium hG (T z) rfl hS
  have hprep : Decay.Prepared (y.b.V (T z)) (Real.exp x) heatCost := by
    rw [← hs]
    exact m.prepared_tape W φ q p r d ht hp hd u j (T z)
  have he := h hw hu hπ htime H htime' hG b hprep v v'
  change (Real.exp x)^6*‖physicalHeatSmoothedKernel htime b.effective (v,v')‖ ≤ _
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Real.exp x)^6)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 6 hw.ne')]
  rfl

end AdmissibleRecord
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeRoutePeelControlN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


private theorem points_time {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {V : Z → UnitTorusOperator} {t s w N z₀ z₁ K c : ℝ} {hs : 0 < s} {ht : 0 < t}
    (h : s = t) (hp : SmallPoints μ V hs w N z₀ z₁ K c) :
    SmallPoints μ V ht w N z₀ z₁ K c := by subst t; exact hp

theorem routed_peel_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (L B : ℝ) (e : TailRange) :
    ∃ (e' : TailRange) (K : ℝ), 0 < K ∧ ∀ᶠ N in atTop,
    ∀ {J : ℝ} {φ : UnitTorusMollifier} {m : Method q.setup} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j →
    PeelPoints a P j x e.f e.z K e.c → ∀ K', NearPoints a P j x e'.f e'.z K' e'.c := by
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.routed_kernel
    (W := W) (L := L) (B := B) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,d,hD,hd,h'⟩ := AdmissibleRecord.routed_kernel
    (W := W) (L := L) (B := B) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE e.strength e.rate
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨F,c,hF,hc,hc'⟩ := double_window hA hb e.strength hz (half_pos e.rate)
  refine ⟨⟨F,min e.z 1,c,hF,hz,hc⟩,K,hK,?_⟩
  filter_upwards [h,h',hg,eventually_ge_atTop (1:ℝ)] with N hm hm' hn hN
  intro J φ m a ha he j hj x hx hp K'
  obtain ⟨hu,hv,hk⟩ := hm ha he hj hx
  have h₀ := hk (Force.peeling x) (by unfold radiusTime; ring)
  have h₁ := (hm' ha he hj hx).2.2 (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
  have hw := Real.exp_pos x
  have hmo (z : Space Ω) := hs x hu hd _ (h₁ z)
  rw [PeelPoints,ha] at hp
  have hr := hn hw hu (Force.peeling x) (min_le_right e.z 1) h₀ hmo
    (μ := supply P) (fun z hz => hp z ⟨hz.1,
      hz.2.trans (min_le_left _ _)⟩)
  have ht : radiusTime x/16 ≤ (Real.exp x)^2 := by
    unfold radiusTime
    linarith only [sq_nonneg (Real.exp x)]
  unfold NearPoints
  rw [ha]
  exact points_time (by change radiusTime x/16+radiusTime x/16 = radiusTime x/8; ring)
    (hc' hw (Force.peeling x) ht hN hv h₀ hr K')


end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance peelRoutedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force Set

theorem routed_cut_bounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ᶠ N in atTop,
    ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1),
    ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W (segment φ ψ t₀ ht₀) q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
      CutBounds a P j x C H (peeling x) := by
  let α : ℝ := 1/16
  have hα : 0 < α := by norm_num [α]
  obtain ⟨A,b,hA,hb,hb'⟩ := segment_mixing W φ ψ m (L+1) B hα
    (diagonal_tail (half_pos hα) _)
  obtain ⟨H,hH,hh⟩ := integrated_mixing hb hA
  obtain ⟨C,hC,hc⟩ := segment_patches W φ ψ m (L+1) B hα
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hb',hc] with N hbc hcp
  intro t₀ ht₀ J a ha he j hj hs x hx
  have hpre : a.Blended P hα A b ∧ a.Covered P hα C := by
    have hu := he.origin
    clear he hs hx hj
    obtain ⟨R,i,c,ξ,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := hu
    exact ⟨hbc (x := ξ) ht₀ hG hn r fit start hp hm ha.symm hα ⟨by linarith, by linarith⟩,
      hcp (x := ξ) ht₀ hG hn r fit start hp hm ha.symm hα ⟨by linarith, by linarith⟩⟩
  obtain ⟨hl,hu⟩ := arc_interval (a := a) hj hx
  obtain ⟨b,hb⟩ := he.frozen hj hx
  have hp := hs.exponential he hj.le
  have hw := Real.exp_pos x
  have ht := mul_pos hα (sq_pos_of_pos hw)
  have hc' : CutBounds a P j x C H ht := by
    unfold CutBounds
    rw [hb]
    refine ⟨fun k => hh k hw (hpre.1 j hj hw hl hu hp b k),?_⟩
    exact hpre.2 j hj hw hl hu b
  have hu {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
      CutBounds a P j x C H hs → CutBounds a P j x C H ht := by subst t; exact id
  exact hu ht (peeling x) (by unfold radiusTime α; ring) hc'

theorem routed_linear_cut (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    LowOrders a P j x (coupling a.i.strength a.i.ε) rates →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → Real.exp x = N^(-20:ℝ)*r →
      LinearCut a P j x r f D c := by
  obtain ⟨C,H,hC,hH,hh⟩ := routed_cut_bounds W φ χ m L B
  obtain ⟨A,b,hA,hb,hk⟩ := AdmissibleRecord.routed_kernel
    (W := W) (L := L) (B := B) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hL : 0 ≤ rates.L := zero_le_one.trans rates.large
  have hM : 0 ≤ rates.L*(2*Real.pi)^2/2 := by positivity
  obtain ⟨c,hc,h⟩ := Point.origin hC hH hM
  refine ⟨c,hc,?_⟩
  intro f D hf hD
  filter_upwards [hh,hk,h hA hb hD hf] with N hn hn' hd
  intro t₀ ht₀ J a ha he j hj hs x hx ho r hr hr' hρ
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
private theorem routed_rate_mono {c d L z : ℝ} (h : d ≤ c) (hL : 0 < L) :
    2*Real.exp (-(c*L*z^2)) ≤ 2*Real.exp (-(d*L*z^2)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hL.le)
      (sq_nonneg _)))) (by norm_num)

theorem routed_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+|Real.log z|) →
    ∀ s : PointCut a j x, (supply P).real {ω | z/4 < |s.projection W (segment φ χ t₀ ht₀) u v ω|} ≤
      2*Real.exp (-(c*N*z^2)) := by
  obtain ⟨c,hc,h⟩ := routed_linear_cut W φ χ m L B rates hm
  obtain ⟨d,hd,h'⟩ := Point.bare_tail
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro f D hf hD
  filter_upwards [h hf hD,eventually_ge_atTop (1:ℝ)] with N hn hl
  intro t₀ ht₀ J a ha he j hj hs ho x hx z hz hz' u v hsep s
  subst N
  have hr := Real.exp_pos x
  have hu := exp_le a hx
  cases s with
  | initial _ =>
    exact (h' W (segment φ χ t₀ ht₀) a.i he.strength hr hu ((threshold hf hl).trans_le hz)
      (peeling x) rfl u v).trans (routed_rate_mono (min_le_right c d) a.i.length_pos)
  | mesh k hk h₀ h₁ =>
    have hb : priorSafe a P k := fun i hi => hs i (hi.trans hk)
    have ht : fineTime a x ∈ a.r.arc k := ⟨h₀,h₁.le⟩
    exact (hn ht₀ rfl he (hk.trans_le hj) hb ht (ho k hk _ ht) hr hu (fineTime_eq a x)
      hz hz' u v hsep (peeling x) rfl).trans (routed_rate_mono (min_le_left c d) a.i.length_pos)

theorem routed_mean (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hm : MovingProbes m) {f D : ℝ} (hf : 0 < f) (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+|Real.log z|) →
    |∫ ω, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) ∂(supply P)| ≤ z/4 := by
  obtain ⟨C,b,hC,hb,hk⟩ := AdmissibleRecord.routed_kernel
    (W := W) (L := L) (B := B) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨A,hA,hE⟩ := edges hb
  obtain ⟨H,hH,h⟩ := Point.mean_bound (μ := supply P)
  filter_upwards [hk,Point.eventual_weight hf (by positivity : 0 ≤ H*(1+C*A)) hD] with N hn hd
  intro t₀ ht₀ J a ha he j hj x hx ho z hz hz' u v hsep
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

private theorem routed_combine {f c d : ℝ} (hf : 0 < f) (hc : 0 < c) (hd : 0 < d) :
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

theorem routed_peel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ {Z : ℝ}, Z ≤ 1 → ∀ s : PointCut a j x, s.Remainder W (segment φ χ t₀ ht₀) f Z D d →
    PeelPoints a P j x f Z D c := by
  obtain ⟨b,hb,h⟩ := routed_tail W φ χ m L B rates hm
  refine ⟨min b d/2, half_pos (lt_min hb hd), ?_⟩
  intro f D hf hD
  filter_upwards [h hf hD,routed_mean W φ χ m L B hm hf hD,routed_combine hf hb hd]
    with N hn hn' hr
  intro t₀ ht₀ J a ha he j hj hs ho x hx h₁ Z hZ s h₂ z hz u v hsep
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
