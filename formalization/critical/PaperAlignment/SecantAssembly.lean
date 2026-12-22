import PaperAlignment.SecantVelocity
import PaperAlignment.SecantGrid

noncomputable section
namespace Critical.LinearFlow.GridLine
open MeasureTheory Set Filter Topology Secant Coordinates
open scoped NNReal Interval
set_option maxHeartbeats 540000

variable {N K W δ D ξ ε C κ : ℝ} {a m G : Kinetic} {v : Fast} {i k : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def lineCost (C D K : ℝ) := 2*Meter.price C D + 3*K + loss K

theorem join_flow {y : ℝ} {F : ℕ → ℝ → Fast} {u : ℕ → Fast}
    {b : ℕ → Kinetic} {H : ℝ}
    (hk : 0 < k) (hm : ∀ i < k, ‖m-b i‖ ≤ 2*N^(-ε)) (hc : Meter.Control D C)
    (hN : 1 ≤ N) (hξ : 2*ξ+δ ≤ ε) (hK : 0 < K) (hδ : 0 < δ)
    (h : ∀ i < k, Meter.FlowPiece μ (b i) m (F i) (part k*y) (part k • G) N K δ D ξ)
    (hs : ∀ i < k, ‖u (i+1)-F i 1‖ + ‖F i 0-u i‖ ≤ H) :
    Secant.Chain (u 0) (u k) (Secant.normalize N y G)
      (lineCost C D K*N^(-δ)*Secant.weight N y G) (k*H) := by
  classical
  have hf i hi := (h i hi).bound hc hN hξ (hm i hi) hK hδ
  choose! g hg using hf
  refine ⟨k,u,g,fun _ => part k,fun _ => H,rfl,rfl,?_,?_,?_⟩
  · simp [part,Finset.sum_const,Finset.card_range,nsmul_eq_mul,hk.ne']
  · simp [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  intro i hi
  obtain ⟨he,hp⟩ := hg i hi
  have hh : 0 ≤ part k := by unfold part; positivity
  have hn : Secant.normalize N (part k*y) (part k • G) = part k • Secant.normalize N y G := by
    change (part k*y,N • part k • G) = (part k*y,part k • N • G)
    rw [smul_comm N]
  have hw : Secant.weight N (part k*y) (part k • G) = part k * Secant.weight N y G := by
    rw [Secant.weight,Secant.weight,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
    ring
  refine ⟨hh,?_,?_⟩
  · rw [hn,hw,mul_left_comm _ (part k)] at hp
    exact hp
  · rw [he _ (right_mem_Icc.mpr zero_le_one),he _ (left_mem_Icc.mpr zero_le_one)]
    exact hs i hi

theorem chain_secant {U₁ U₂ G₁ G₂ : Kinetic} {y₁ y₂ Y₁ Y₂ B J : ℝ}
    (hn : 2 ≤ N)
    (h : Secant.Chain (Secant.normalize N Y₁ U₁) (Secant.normalize N Y₂ U₂)
      (Secant.normalize N (y₂-y₁) (G₂-G₁)) (B*Secant.weight N (y₂-y₁) (G₂-G₁)) J) :
    ‖(U₂-U₁)-(G₂-G₁)‖ + N⁻¹*|(Y₂-Y₁)-(y₂-y₁)| ≤
      2*B*(‖G₂-G₁‖ + N⁻¹*|y₂-y₁|) + 2*J/N := by
  have ht := Secant.sec h
  have hn' : 0 < N := by linarith only [hn]
  simp only [Secant.normalize,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hn',Secant.weight] at ht
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ = |(Y₂-Y₁)-(y₂-y₁)| + N * ‖(U₂-U₁)-(G₂-G₁)‖ := by field_simp; ring
    _ ≤ 2 * (B * (|y₂-y₁| + N * ‖G₂-G₁‖) + J) := ht
    _ = _ := by field_simp; ring

end Critical.LinearFlow.GridLine
