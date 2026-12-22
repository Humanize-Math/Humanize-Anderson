import Critical.SpatialWitness

/-! A bound on the number of large local observations gives the
complete deterministic history on the complementary event. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}

def Modest (o : Optic Z β) (q : Plan β) (ξ H n : ℝ) :=
  loss q n ≤ 1/2 ∧ spillFactor o q ξ*leak q n*Real.exp (H*priceFactor o q ξ)
    ≤ Real.exp (2*speed β) - Real.exp (speed β)

theorem modest (o : Optic Z β) (q : Plan β) (ξ H : ℝ) :
    ∀ᶠ M : ℝ in atTop, Modest o q ξ H ⌊M⌋₊ := by
  have hf : Tendsto (fun M : ℝ => (⌊M⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hh : Tendsto (fun M : ℝ => leak q ⌊M⌋₊) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hf)
  have he := hh.const_mul (2/β)
  have hv := (hh.const_mul (spillFactor o q ξ)).mul_const (Real.exp (H*priceFactor o q ξ))
  rw [mul_zero] at he
  rw [mul_zero,zero_mul] at hv
  have hs : 0 < speed β := div_pos q.beta (by norm_num)
  have h₀ : 0 < Real.exp (2*speed β) - Real.exp (speed β) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith only [hs]))
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hv.eventually (gt_mem_nhds h₀)] with M h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

theorem Channel.histories (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (hM : a.i.length = M) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (f : Space Ω → UnitTorusL2)
    (top : ∀ z, Top (a.pre j) z (f z) (Real.exp t) ξ A)
    (hh : Rare a W₀ j t (o.κ/6) o.γ p.d p.K H) :
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*M) ∧
      ∀ z ∉ E, History (f z) a.τ β M o.ξ (initialCost o A ξ)
        (2*gain o ξ) (H*priceFactor o q ξ) := by
  classical
  obtain ⟨E,hE,hp,he⟩ := hh
  rw [hM] at hp
  obtain ⟨k,hk,h₁,h₂⟩ := final_index hm h.bottom
    (by linarith only [h.small.unit,h.pos])
  refine ⟨E,hE,hp,?_⟩
  intro z hz
  have im := h.image o (f z) hA (h₁ k le_rfl)
  have hq := price_nn o q ξ
  refine ⟨k,width t k,_,_,_,_,_,_,_,
    im.small.pos,im.small.unit,h₂,hk,hq,mul_nonneg (spill_nn o q ξ) (leak_nn q (ticks a)),
    p.far,ht.2,dynamic h o (top z) hi hA ht.1 p.positive p.unit h₁,?_,?_⟩
  · intro x
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (he z hz k x)) hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hr,ha⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hr,witnessed p (h₁ (i+1) (Finset.mem_range.mp hr)) ha⟩
  · intro T _ hT
    exact (regain h (top z) hi hA ht.1 im hT).1

end Critical.Shield.Spatial
