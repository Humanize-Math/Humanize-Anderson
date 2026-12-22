import Critical.JointPointCut

/-! The kernel, patch, and linear slot estimates at the first contact
do not involve the mass window. This places the window quantifier
after all constants in the linear tail bound. -/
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





theorem common_kernel (q : Plan β) {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ᶠ N in atTop,
    ∀ {J : ℝ} {m : Method q.setup} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j →
      Real.exp x ≤ 1 ∧ (∀ f, Measurable fun z => courseField a j x z f) ∧
      ∀ {t : ℝ} (ht : 0 < t), t = α*(Real.exp x)^2 →
      ∀ z, KernelCost ht (Real.exp x) C γ (courseField a j x z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Mass.kernel_exponential hα q.setup.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,γ,hc,hγ,?_⟩
  filter_upwards [small_sections q.setup.beta] with N hN
  intro J m a ha he j hj x hx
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


open Alarm.Mass.Force
theorem cut_bounds (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ᶠ N in atTop,
    ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N → AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
      CutBounds a P j x C H (peeling x) := by
  let α : ℝ := 1/16
  have hα : 0 < α := by norm_num [α]
  obtain ⟨A,b,hA,hb,hb'⟩ := physical_mixing W φ m (L+1) B hα
    (diagonal_tail (half_pos hα) _)
  obtain ⟨H,hH,hh⟩ := integrated_mixing hb hA
  obtain ⟨C,hC,hc⟩ := physical_patches W φ m (L+1) B hα
  refine ⟨C,H,hC,hH,?_⟩
  filter_upwards [hb',hc] with N hbc hcp
  intro J a ha he j hj hs x hx
  have hpre : a.Blended P hα A b ∧ a.Covered P hα C := by
    have hu := he.origin
    clear he hs hx hj
    obtain ⟨R,i,c,ξ,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := hu
    exact ⟨hbc (x := ξ) hG hn r fit start hp hm ha.symm hα ⟨by linarith, by linarith⟩,
      hcp (x := ξ) hG hn r fit start hp hm ha.symm⟩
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


theorem linear_cut (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) :
    ∃ c : ℝ, 0 < c ∧ ∀ {f D : ℝ}, 0 < f → 0 ≤ D →
    ∀ᶠ N in atTop, ∀ {J : ℝ} {a : Course (Space Ω) m}, a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    ∀ {j}, j < a.r.k → priorSafe a P j → ∀ {x}, x ∈ a.r.arc j →
    LowOrders a P j x (coupling a.i.strength a.i.ε) rates →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → Real.exp x = N^(-20:ℝ)*r →
      LinearCut a P j x r f D c := by
  obtain ⟨C,H,hC,hH,hh⟩ := cut_bounds W φ m L B
  obtain ⟨A,b,hA,hb,hk⟩ := common_kernel
    (W := W) (φ := φ) (L := L) (B := B) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have hL : 0 ≤ rates.L := zero_le_one.trans rates.large
  have hM : 0 ≤ rates.L*(2*Real.pi)^2/2 := by positivity
  obtain ⟨c,hc,h⟩ := Point.origin hC hH hM
  refine ⟨c,hc,?_⟩
  intro f D hf hD
  filter_upwards [hh,hk,h hA hb hD hf] with N hn hn' hd
  intro J a ha he j hj hs x hx ho r hr hr' hρ
  subst N
  obtain ⟨_,hv,hv'⟩ := hn' rfl he hj.le hx
  have hk := hv' (peeling x) (by unfold radiusTime; ring)
  obtain ⟨k⟩ := he.kernel hm hj hx hv hA hb hk
  obtain ⟨hw,hp⟩ := hn rfl he hj hs hx
  have hvar := ho.variance he k
  intro z hz hz' u v hsep s hs' hs''
  rw [Point.Stationary.tail (he.stationary hm hj.le hx)]
  have heq : dist u v = ‖v-u‖ := by rw [dist_comm,dist_eq_norm]
  exact hd k φ hr hr' hρ rfl hk (hw k) hvar hp hz hz' (v-u) (heq ▸ hsep) hs' hs''


end Critical.Shield.Method.SelectionBounds
