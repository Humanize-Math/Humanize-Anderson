import PaperAlignment.ShapeCellSmall
import PaperAlignment.ShapeHighHeat
import PaperAlignment.ShapeMeanControl
import Critical.AnnulusPowerSupply

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance movedMod_moderateProjection : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J cap : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force

theorem segment_tilted_cut (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D : ℝ}, 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    LowOrders a P j x (coupling a.i.strength a.i.ε) rates →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → Real.exp x = N^(-20:ℝ)*r →
      TiltedCut a P j x r D c := by
  obtain ⟨C,H,hC,hH,hh⟩ := segment_cut_bounds W φ ψ m L B J
  obtain ⟨A,b,hA,hb,hk⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hL : 0 ≤ rates.L := zero_le_one.trans rates.large
  have hM : 0 ≤ rates.L*(2*Real.pi)^2/2 := by positivity
  obtain ⟨c,hc,h⟩ := Point.moderate_origin hC hH hM
  refine ⟨c,hc,?_⟩
  intro D hD
  filter_upwards [hh,hk,h hA hb hD] with N hn hn' hd
  intro tₛ htₛ a ha he j hj hs x hx ho r hr hr' hρ
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  obtain ⟨_,hv,hv'⟩ := hn' rfl he hj.le hx
  have hk := hv' (peeling x) (by unfold radiusTime; ring)
  obtain ⟨k⟩ := he.kernel hm hj hx hv hA hb hk
  obtain ⟨hw,hp⟩ := hn htₛ rfl he hj hs hx
  have hvar := ho.variance he k
  intro z hz hz' u v hsep s hs' hs'' R hR hr₀ hd₀
  rw [Point.Stationary.tail (he.stationary hm hj.le hx)]
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  exact hd k φₛ hr hr' hρ rfl hk (hw k) hvar hp hz hz' (v-u) (heq ▸ hsep) hs' hs'' hR hr₀ (heq ▸ hd₀)

namespace PointCut

private theorem segment_moderate_mono {c d L z : ℝ} (h : d ≤ c) (hL : 0 < L) :
    2*Real.exp (-(c*L*z^2)) ≤ 2*Real.exp (-(d*L*z^2)) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hL.le)
      (sq_nonneg _)))) (by norm_num)

theorem segment_moderate_tail (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {D : ℝ}, 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a →
    ∀ {j}, j ≤ a.r.k → priorSafe a P j → Earlier a P j rates →
    ∀ {x}, x ∈ a.r.arc j → ∀ {z}, 1/N ≤ z → z ≤ 1 →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
    ∀ {R : ℝ}, 1 ≤ R → R ≤ N → R ≤ Real.exp (dist u v/Real.exp x) →
    ∀ s : PointCut a j x, (supply P).real {ω | z/4 < |s.projection W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) u v ω|} ≤
      2*Real.exp (-(c*(N*R)*z^2)) := by
  obtain ⟨c,hc,h⟩ := segment_tilted_cut W φ ψ m L B J rates hm
  obtain ⟨d,hd,h'⟩ := Point.moderate_bare
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro D hD
  filter_upwards [h hD,eventually_ge_atTop (1:ℝ)] with N hn hl
  intro tₛ htₛ a ha he j hj hs ho x hx z hz hz' u v hsep R hR hr₀ hd₀ s
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  have hr := Real.exp_pos x
  have hu := exp_le a hx
  cases s with
  | initial _ =>
    exact (h' W φₛ a.i he.strength hr hu ((one_div_pos.mpr a.i.length_pos).trans_le hz)
      (peeling x) rfl u v hR hd₀).trans (segment_moderate_mono (min_le_right c d) (mul_pos a.i.length_pos (zero_lt_one.trans_le hR)))
  | mesh k hk h₀ h₁ =>
    have hb : priorSafe a P k := fun i hi => hs i (hi.trans hk)
    have ht : fineTime a x ∈ a.r.arc k := ⟨h₀,h₁.le⟩
    exact (hn htₛ rfl he (hk.trans_le hj) hb ht (ho k hk _ ht) hr hu (fineTime_eq a x)
      hz hz' u v hsep (peeling x) rfl hR hr₀ hd₀).trans (segment_moderate_mono (min_le_left c d) (mul_pos a.i.length_pos (zero_lt_one.trans_le hR)))

end PointCut
end Critical.Shield.Method

end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance movedMod_moderateAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J cap : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

theorem segment_moderate_average (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (hm : MovingProbes m) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j → FirstAt a P j x →
    ∀ u v : UnitTorus, dist u v / Real.exp x ≤ D*(1+Real.log N) →
    |∫ ω, Point.eval (peeling x) (Real.exp x) u v (courseField a j x ω) ∂(supply P)| ≤ N^(-17/32:ℝ)/4 := by
  obtain ⟨C,b,hC,hb,hk⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨A,hA,hE⟩ := edges hb
  obtain ⟨H,hH,h⟩ := Point.mean_bound (μ := supply P)
  filter_upwards [hk,Point.moderate_weight (by positivity : 0 ≤ H*(1+C*A)) hD] with N hn hd
  intro tₛ htₛ a ha he j hj x hx ho u v hsep
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  obtain ⟨hu,_,hk⟩ := hn rfl he hj hx
  obtain ⟨hv,hs⟩ := he.control_stationary hm hj hx
  have hg : coupling a.i.strength a.i.ε = a.i.strength/Real.sqrt a.i.length := rfl
  have h₀ : 0 ≤ coupling a.i.strength a.i.ε :=
    div_nonneg a.i.coupling_pos.le (Real.sqrt_nonneg _)
  have h₁ : coupling a.i.strength a.i.ε ≤ (2*Real.pi)/Real.sqrt a.i.length := by
    rw [hg]
    exact div_le_div_of_nonneg_right he.strength (Real.sqrt_nonneg _)
  have h₂ := hk (half_pos (peeling x)) (by unfold radiusTime; ring)
  refine le_trans ?_ (hd h₀ h₁ (by positivity) hsep)
  exact h hu h₀ hC hA hE hv hs h₂ ho u v

end PointCut
end Critical.Shield.Method

end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance movedMod_moderateCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J cap : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force

theorem segment_moderate_initial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (J : ℝ)
    (hl : 0 ≤ L+1) (hb : 0 < B) (hm : m.Profiles) (hmv : MovingProbes m)
    {d f K : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → ∀ {j}, ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, z = roughThreshold f N 4 → z ≤ η → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      (supply P).real {ω | moderateFloor N/8 < |s.initialDiff u v W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) ω|} ≤ 4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨A,hA,hp⟩ := Boot.segment_initial_price_point W φ m (L+1) B ψ hmv
    (by positivity : 0 ≤ |J| *(2*Real.pi)^2)
  obtain ⟨H,γ,N₀,hH,hγ,ht⟩ := Boot.segment_first_tape (L:=L+1) (B:=B) W φ ψ m hm
  obtain ⟨C,hC,hh⟩ := segment_at_origin W φ ψ m hl hb hH hγ hA hK 8
  obtain ⟨η,hη,h⟩ := moderate_first_payment (μ := supply P) (zero_lt_one.trans_le hC) hf hd 8 16
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),eventually_ge_atTop N₀,
    eventually_ge_atTop (2*Real.pi),eventually_ge_atTop (2*(max φ.radius ψ.radius+3))] with N h' hn hN hπ hε
  intro tₛ htₛ a ha ho j x hx s z hz he hu u v hsep
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  have hz' := (threshold hf hn).trans_le hz.ge
  have hw' : 0 < moderateFloor a.i.length := by have := a.i.length_pos;unfold moderateFloor;positivity
  cases s with
  | mesh i hi hlo hup =>
    simp only [mesh_initial,abs_zero,not_lt.mpr (by positivity : 0 ≤ moderateFloor a.i.length/8),
      Set.setOf_false,measureReal_empty]
    positivity
  | initial h₀ =>
    let S : Course (Space Ω) m → Prop := fun _ => True
    let b : Visit (law P : Measure (Space Ω)) S :=
      ⟨a,trivial,0,ho.steps,(a.r.tiles 0).label 0,fun j h => (Nat.not_lt_zero _ h).elim⟩
    have heq : Boot.start b = a.r.logPoint 0 := by
      rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
      rfl
    have h₁ : Boot.start b ≤ x := heq.le.trans ((a.r.logPoint_mono (Nat.zero_le j)).trans hx.1)
    have h₂ : x - 20*Real.log a.i.length ≤ Boot.start b := by
      rw [heq]
      refine le_trans (le_of_eq ?_) h₀.le
      unfold fineTime
      rw [Real.log_mul (Real.rpow_pos_of_pos a.i.length_pos _).ne' (Real.exp_pos _).ne',
        Real.log_rpow a.i.length_pos,Real.log_exp]
      ring
    let w := Real.exp (Boot.start b)
    have hw := Real.exp_pos (Boot.start b)
    have hR := Real.exp_pos x
    have h₃ : w ≤ Real.exp x := Real.exp_le_exp.mpr h₁
    have h₄ : |Real.log (w/Real.exp x)| ≤ 20*Real.log a.i.length := by
      rw [Real.log_div hw.ne' hR.ne',Real.log_exp,Real.log_exp,abs_of_nonpos (sub_nonpos.mpr h₁)]
      linarith only [h₂]
    obtain ⟨c,hc,hstrength,hsize⟩ := starting_size ho hn
    have hstat : Point.Stationary (supply P) (Boot.first b) := (Boot.first_covariant (v := b) hc hmv).stationary
    have hsep' : ‖v-u‖ / Real.exp x ≤ K*(1+|Real.log z|) := by
      rw [dist_comm,dist_eq_norm] at hsep
      exact hsep
    obtain ⟨cell⟩ := hh htₛ ho.origin hn hw h₃ (exp_le a hx) (peeling x) rfl
      (V := Boot.first b) (Boot.first_measurable hc hmv)
      (by intro t htime; exact hp htₛ (v := b) hc hn hπ hε hstrength hsize 8 htime) (by
        intro _
        refine ⟨0,ho.steps,((Scan.full b).time 0).ge,?_⟩
        intro t htime ht'
        subst t
        exact ht htₛ (v := b) ho.origin hN) hz' hu (v-u) hsep'
    refine h' hz he hu (div_pos hw hR) ((div_le_one hR).mpr h₃) h₄
      (E := changed φₛ (Seed.copy W 0) B a.i) ?_ ?_ (hstat.tail (peeling x)
        (Real.exp x) u v (moderateFloor a.i.length/8)) cell
    · have hstart := ho.origin.start
      exact hstart.price.trans (Real.exp_le_exp.mpr (by
        linarith only [hstart.high,a.i.length_pos]))
    intro ω hω
    exact (Boot.centered_eval (v := b) hc (peeling x) (Real.exp x) u v ω hω).symm

end PointCut
end Critical.Shield.Method

end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance movedMod_moderatePricesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {β B L J cap : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

open OffBall Force
local instance movedMod_moderatePricesSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

theorem segment_moderate_flow_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : 0 ≤ L+1) (hb : 0 < B) (he : e.z ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ N in atTop,
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a →
      ∀ {j}, j ≤ a.r.k → priorSafe a P j → ∀ {rates}, Past a P j rates e K →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold e.f N 4 = z → z ≤ e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      ∀ i ∈ Finset.Ico s.first (j+1),
        (supply P).real {ω | moderateFloor N/16*fraction j i < |s.flow P u v i ω|} ≤
          4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨K₀,D,h₀,hD,hleft⟩ := segment_left_entries W φ ψ m L B J hm hmv e he
  obtain ⟨A,hA,hp⟩ := segment_motion_price W φ ψ m L B J hmv hD
  obtain ⟨H,γ,hH,hγ,ht⟩ := segment_motion_tape W φ ψ m (L+1) B hm
  refine ⟨K₀,h₀,?_⟩
  intro K hK
  obtain ⟨C,hC,hh⟩ := segment_at_fixed W φ ψ m hl hb hH hγ hA (h₀.le.trans hK) 8
  have h := moderate_arc P m (zero_lt_one.trans_le hC) e.strength hd 8 16
  filter_upwards [hleft,hp,ht,h,eventually_ge_atTop (1:ℝ)] with N hL hp' ht' h' hn
  intro tₛ htₛ a ha ho j hj hs rates past x hx s z hz hs₂ u v hsep i hi
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
  have hi' := Nat.le_of_lt_succ hi₁
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.interval hi₀ hi' hx
  have hz' := (threshold e.strength hn).trans_le hz.le
  rcases (hi'.trans hj).eq_or_lt with heq|hii
  · have hlast : a.r.arc i = {a.r.logPoint i} := by rw [heq,a.r.last_arc]
    rw [hlast,Set.mem_singleton_iff] at h₁ h₂
    have hu := fraction_pos hi'
    simp only [flow,h₁,h₂,sub_self,abs_zero,not_lt.mpr
      (by have := a.i.length_pos;unfold moderateFloor;positivity : 0 ≤ moderateFloor a.i.length/16*fraction j i),Set.setOf_false,measureReal_empty]
    positivity
  have hs' : priorSafe a P i := fun t h => hs t (h.trans_le hi')
  have h₅ := hL htₛ rfl ho (hz.le.trans hs₂) hs hK past hx s i hi₀ hi' hii
  have h₆ := hp' htₛ rfl ho hii hs' h₁ h₂ h₃ h₅
  have h₇ := ht' htₛ ho.origin rfl i hii hs' _ h₁ _ h₂ h₃
  have hc := (ho.control_stationary hmv hii.le h₂).1
  have hd' := (ho.control_stationary hmv hii.le h₁).1
  have hcov := (covariant ho hmv hii.le h₂).sub (covariant ho hmv hii.le h₁)
  have hstat : Point.Stationary (supply P) (motion a i (s.left i) (right a j x i)) :=
    hcov.stationary
  have hflow : s.flow P u v i =
      Point.linear (supply P) (motion a i (s.left i) (right a j x i)) (peeling x)
        (Real.exp x) u v := linear_sub hc hd' (peeling x) (Real.exp x) u v
  rw [hflow,hstat.tail]
  refine h' rfl hj hx s hz.symm (hs₂.trans he) hi (Classical.choice ?_)
  rw [ratioAt,Real.exp_sub]
  have h₈ := (path_scales hii hs' h₁ h₂ h₃).2.2.2.1
  have h₉ : radiusTime (s.left i)/16 ≤ (Real.exp (right a j x i))^2/16 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr h₃) 2) (by norm_num)
  rw [dist_comm,dist_eq_norm] at hsep
  exact hh htₛ ho.origin hn (Real.exp_pos _) (Real.exp_le_exp.mpr h₄) (exp_le a hx)
    (peeling x) rfl (V := motion a i (s.left i) (right a j x i))
    (fun f => (hc.meas f).sub (hd'.meas f)) (peeling _) h₉ h₆
    (fun _ => ⟨i,hii,h₈,h₇⟩) hz' (hs₂.trans he) (v-u) hsep


theorem segment_moderate_jump_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) {L B : ℝ} (J : ℝ)
    (hl : 0 ≤ L+1) (hb : 0 < B) (hm : m.Profiles) (hmv : MovingProbes m)
    {d f K : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) q m L B J a → ∀ {j}, j ≤ a.r.k → priorSafe a P j →
      ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold f N 4 = z → z ≤ 1 →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
      ∀ i ∈ Finset.Ico s.first j,
      (supply P).real {ω | moderateFloor N/16*fraction j i < |jump P u v a x i ω|} ≤
        4*Real.exp (-(2*d*N*z^2)) := by
  obtain ⟨A,hA,hp⟩ := segment_pulse_price W φ ψ m (L+1) B hm
  obtain ⟨H,γ,hH,hγ,ht⟩ := segment_pulse_tape W φ ψ m (L+1) B hm
  obtain ⟨C,hC,hh⟩ := segment_at_origin W φ ψ m hl hb hH hγ hA hK 8
  have h := moderate_arc P m (zero_lt_one.trans_le hC) hf hd 8 16
  filter_upwards [hp,ht,h,eventually_ge_atTop (1:ℝ)] with N hp' ht' h' hn
  intro tₛ htₛ a ha ho j hj hs x hx s z hz hu u v hsep i hi
  subst N
  let φₛ := TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Ico.mp hi
  have hi' := hi₁.trans_le hj
  have hs' : priorSafe a P (i+1) := fun l hl => hs l (hl.trans_le hi₁)
  have hc := (ho.control_stationary hmv hi' (a.r.arc_left (i+1))).1
  have hd' := (ho.control_stationary hmv hi'.le (a.r.arc_right i)).1
  have hcov := (covariant ho hmv hi' (a.r.arc_left (i+1))).sub
    (covariant ho hmv hi'.le (a.r.arc_right i)).lift
  have hstat : Point.Stationary (supply P) (pulseField a i) := hcov.stationary
  have hjump : jump P u v a x i =
      Point.linear (supply P) (pulseField a i) (peeling x) (Real.exp x) u v :=
    linear_sub hc hd' (peeling x) (Real.exp x) u v
  rw [hjump,hstat.tail]
  have hi₂ : i ∈ Finset.Ico s.first (j+1) :=
    Finset.mem_Ico.mpr ⟨hi₀,hi₁.trans (Nat.lt_succ_self j)⟩
  refine h' rfl hj hx s hz.symm hu hi₂ (Classical.choice ?_)
  rw [ratioAt,right,if_neg hi₁.ne,Real.exp_sub]
  have hhx : Real.exp (a.r.logPoint (i+1)) ≤ Real.exp x :=
    Real.exp_le_exp.mpr ((a.r.logPoint_mono hi₁).trans hx.1)
  have hz' := (threshold hf hn).trans_le hz.le
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  obtain ⟨cell⟩ := hh htₛ ho.origin hn (Real.exp_pos _) hhx (exp_le a hx) (peeling x) rfl
    (V := pulseField a i) (fun f => (hc.meas f).sub (hd'.meas f))
    (by intro t ht; exact hp' htₛ ho.origin rfl i hi' hs' 8 ht) (by
      intro hsmall
      have hi₃ : i+1 < a.r.k := by
        by_contra! hle
        have hj' : j = a.r.k := le_antisymm hj (hle.trans hi₁)
        rw [hj',a.r.last_arc,Set.mem_singleton_iff] at hx
        rw [le_antisymm hi' hle,← hx] at hsmall
        linarith only [hsmall,Real.exp_pos x]
      refine ⟨i+1,hi₃,?_,ht' htₛ ho.origin rfl i hi₃ hs'⟩
      rw [Mesh.logPoint,min_eq_left hi',Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),
        Real.sq_sqrt (a.r.pos _).le])
    hz' hu (v-u) (heq ▸ hsep)
  exact ⟨cell⟩

end PointCut
end Critical.Shield.Method

end

