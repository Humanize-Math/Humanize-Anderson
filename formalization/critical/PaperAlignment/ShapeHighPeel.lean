import Critical.JointHighComplete
import PaperAlignment.ShapeSegment

/-! The rough kernel comparison uses only corridor and matrix bounds.
Its constants remain fixed even for profiles unrelated by interpolation. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighPeelRangeN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem shared_kernel (q : Plan β) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {φ : UnitTorusMollifier} {m : Method q.setup} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j →
      Real.exp x ≤ 1 ∧ (∀ f, Measurable fun z => courseField a j x z f) ∧
      ∀ {t : ℝ} (ht : 0 < t), t = α*(Real.exp x)^2 →
      ∀ z, KernelCost ht (Real.exp x) C γ (courseField a j x z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Mass.kernel_exponential hα q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,γ,hc,hγ,?_⟩
  filter_upwards [small_sections q.setup.beta] with N hN
  intro φ m a ha he j hj x hx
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
local instance instShapeHighPeelControlN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem shared_peel_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (q : Plan β) (L B J : ℝ) (e : TailRange) :
    ∃ (e' : TailRange) (K : ℝ), 0 < K ∧ ∀ᶠ N in atTop,
    ∀ {φ : UnitTorusMollifier} {m : Method q.setup} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j →
    PeelPoints a P j x e.f e.z K e.c → ∀ K', NearPoints a P j x e'.f e'.z K' e'.c := by
  obtain ⟨A,b,hA,hb,h⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,d,hD,hd,h'⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/32) (by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE e.strength e.rate
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨F,c,hF,hc,hc'⟩ := double_window hA hb e.strength hz (half_pos e.rate)
  refine ⟨⟨F,min e.z 1,c,hF,hz,hc⟩,K,hK,?_⟩
  filter_upwards [h,h',hg,eventually_ge_atTop (1:ℝ)] with N hm hm' hn hN
  intro φ m a ha he j hj x hx hp K'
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
