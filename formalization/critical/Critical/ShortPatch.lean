import Critical.ShortHeated
import Critical.ShortLocal
import Critical.ShortCover
import Critical.ShortWeights
import Critical.HeatProduct
import Critical.HeatInput
import Critical.ShiftLayers
import Critical.ShortData

/-! Section 13. Construct the modified observation from the actual
short potential. There are no independent witnesses for X, Q or Y. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout PositiveEnd
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000

def lowerHeat := HeatVectors.ψCube_lower.choose
theorem lowerHeat_pos : 0 < lowerHeat := HeatVectors.ψCube_lower.choose_spec.1

def momentCost (K : ℝ) := 4*Real.pi^2 + (fee K)^5*K
theorem momentCost_pos {K : ℝ} (hk : 0 ≤ K) : 0 < momentCost K :=
  add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans (fee_one hk)) _) hk)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} (b : Record.Band φ W N D ξ a)
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box) (l : Loss) (δ B K ρ : ℝ)

local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))

structure ExpansionData where
  y : ShortAt b w
  upper : ShortAt b (N^(1/50:ℝ)*w)
  shifts : ShiftLayers b
  gap : b.layers.δ = δ
  kinetic : b.layers.B = B
  count : (b.layers.k:ℝ) ≤ l.K*N
  sites : ∀ i < b.layers.k, ∀ t ∈ Set.Icc (0:ℝ) 1,
    l.Local (sigma b) b.β N (b.layers.layer i).t
      (traceMean μ₀ (((b.layers.layer i).layer μ₀).level.Y N))
      (siteMean μ₀ (b.layers.inverse (sigma b) i)) t
  cover : Cover μ₀ N
  kernels : KernelTests (y.heated hw h₁ z) μ₀ hw z N K ρ
  constants : ShortAt.Enough b.layers.δ K
  spatial : ProbabilityMeasure UnitTorus
  point : PointInput μ₀ (spatial : Measure UnitTorus) N K
  localize : ∀ᵐ ω ∂μ₀, ∃ v : y.Vector hw h₁ z ω (point.size ω),
    ω ∉ cover.bad → y.LocalBounds upper hw h₁ z ω v.u K

namespace ExpansionData
variable {b hw h₁ z l δ B K ρ} (h : ExpansionData b hw h₁ z l δ B K ρ)
local notation "d₀" => h.y.random hw h₁ z
local notation "b₀" => signalSize lowerHeat ρ

theorem envelope (ha : reference b.p = HeatVectors.a z)
    (hp : Paid N K δ w (Real.exp (-(b.β*N)))) :
    ∃ F : Ω × ℝ → ℝ, Measurable F ∧ Integrable (fun ω => F ω^5) μ₀ ∧
      (∫ ω, F ω^5 ∂μ₀) ≤ K*N^(1/100:ℝ) ∧
      ∀ᵐ ω ∂μ₀, 1 ≤ F ω ∧ h.y.Weighted hw h₁ z ω (F ω) ∧
        (ω ∉ h.cover.bad → Nonempty (h.y.Localized h.upper hw h₁ z ω K (F ω))) := by
  obtain ⟨hi,hb⟩ := h.point.moment_F b.param.hn
  refine ⟨h.point.F,h.point.F_meas,hi,hb,?_⟩
  filter_upwards [h.localize] with ω ho
  obtain ⟨v,hv⟩ := ho
  refine ⟨h.point.one_F ω,v.scalar h.point,fun hω => ?_⟩
  rw [← h.gap] at hp
  exact (hv hω).localize h.point v ha h.constants hp

theorem budget (ha : reference b.p = HeatVectors.a z) (hk : 0 ≤ K) (hρ : 0 < ρ)
    (hs : 7*(K*N^(-1/100:ℝ)) ≤ lowerHeat*ρ^2)
    (hp : Paid N K δ w (Real.exp (-(b.β*N)))) :
    (d₀).Budget μ₀ h.cover.bad b.p.g (b₀/N) N (momentCost K) b₀ := by
  have hn := zero_lt_one.trans_le b.param.hn
  have hf := fee_one hk
  have hf' := zero_le_one.trans hf
  have hc := h.y.heated_signal hw h₁ z h.kernels lowerHeat_pos hρ
    (HeatVectors.ψCube_lower.choose_spec.2 hw h₁ z) hs
  refine ⟨h.cover.measurable,b.p.g_positive,(ShortAt.coupling b).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hf' 5) hk)) hn.le),le_rfl,?_,hc⟩
  obtain ⟨F,hm,hi,hu,ht⟩ := h.envelope ha hp
  refine ⟨fun ω => fee K*F ω,measurable_const.mul hm,?_,?_,?_⟩
  · simp_rw [mul_pow]
    exact hi.const_mul _
  · simp_rw [mul_pow]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hu (pow_nonneg hf' 5)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (by positivity))
  · filter_upwards [ht] with ω ho
    have hu := zero_le_one.trans ho.1
    have hh := le_mul_of_one_le_left hu hf
    obtain ⟨hX,hQ⟩ := ho.2.1.bounds
    refine ⟨hu.trans hh,hX.trans (mul_le_mul_of_nonneg_left hh b.p.g_positive.le),
      hQ.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _)),fun hω => ?_⟩
    let x := (ho.2.2 hω).some
    rw [← h.gap] at hp
    exact ⟨_,_,x.T,x.u,h.y.expansion hw h₁ z ha ω,x.error ha hk ho.1 hp⟩

include h in
theorem localData (ha : reference b.p = HeatVectors.a z) (hk : 0 ≤ K) (hρ : 0 < ρ)
    (hs : 7*(K*N^(-1/100:ℝ)) ≤ lowerHeat*ρ^2)
    (hp : Paid N K δ w (Real.exp (-(b.β*N)))) :
    Nonempty (LocalData b ((heatFamily hw h₁).translates z) l δ B (32*momentCost K) b₀) := by
  have hr := (d₀).raw (h.budget ha hk hρ hs hp)
  obtain ⟨Y,s,hy,he⟩ := hr.estimate (zero_lt_one.trans_le b.param.hn) (momentCost_pos hk)
  exact ⟨⟨h.y.evolution,h.shifts.terminal h.y.evolution,h.gap,h.kinetic,h.count,h.sites,Y,s,h.cover.bad,
    h.cover.measurable,h.cover.rare b.param.hn,
    fun ω hω => by rw [← h.y.eval hw h₁ z ω]; exact hy ω hω,
    _,_,_,he⟩⟩

end ExpansionData
end Critical.ShortTest
