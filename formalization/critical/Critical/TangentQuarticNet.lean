import Critical.TangentQuarticRegular
import Critical.SeedPacking
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticNetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticNetProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




variable {D : ℝ}

theorem finite_cells (hs : 0 < s) (hu : s ≤ 1) (hm : 8 ≤ M)
    (x : UnitTorus) :
    ∃ U : Finset UnitTorus, (U.card:ℝ) ≤ M^20 ∧
      ∀ p : UnitTorus, dist p x < M^2*s → ∃ p' ∈ U, dist p p' ≤ s/M^2 := by
  classical
  have hM : 1 ≤ M := by linarith
  have h' : 0 < M := by linarith
  have hw : 0 < s/M^2 := by positivity
  have hr := div_le_self hs.le (one_le_pow₀ (n:=2) hM)
  obtain ⟨p⟩ := Seed.cover hw
  let R := M^4+1
  have hR : 0 < R := by unfold R; positivity
  let W := Finset.univ.filter (fun i => x ∈ Metric.ball (p.center i) (R * (s/M^2)))
  refine ⟨W.image p.center,?_,?_⟩
  · have hc := p.overlap hw (hr.trans hu) hR x
    simp only [Set.indicator,Finset.sum_boole] at hc
    have hg : 2*R+1 ≤ M^5 := by
      unfold R
      nlinarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg h'.le 4),one_le_pow₀ (n:=4) hM]
    refine le_trans (Nat.cast_le.mpr Finset.card_image_le) (hc.trans ?_)
    simpa only [←pow_mul] using pow_le_pow_left₀ (by positivity) hg 4
  intro u hu
  refine ⟨p.center (p.label u),Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,?_⟩),p.near u⟩
  rw [Metric.mem_ball]
  rw [dist_comm u x] at hu
  exact (dist_triangle x u _).trans_lt ((add_lt_add_of_lt_of_le hu (p.near u)).trans_eq
    (by unfold R; field_simp; ring))

theorem peak_net (hs : 0 < s) (hu : s ≤ 1) (hm : 8 ≤ M) (hD : 0 ≤ D)
    (hd : 16*D/M^2 ≤ d) (x : UnitTorus)
    (Y : Z → Edge → ℂ) [IsProbabilityMeasure μ]
    (hy : ∀ (z : Z), ∀ p q p' q' : UnitTorus, dist p p' ≤ s → dist q q' ≤ s →
      s^4*‖Y z (p,q) - Y z (p',q')‖ ≤ D*(dist p p'/s + dist q q'/s))
    (hp : ∀ p q, μ.real {z | d/8 < s^4*‖Y z (p,q)‖} ≤ 1/M^51) :
    μ.real {z | Peak (Y z) x s (M^2) (d/4)} ≤ 1/M^11 := by
  classical
  have hM : 1 ≤ M := by linarith
  have h' : 0 < M := by linarith
  have hr := div_le_self hs.le (one_le_pow₀ (n:=2) hM)
  obtain ⟨U,hU,h⟩ := finite_cells hs hu hm x
  let E (p : Edge) := {z | d/8 < s^4*‖Y z p‖}
  have hh : {z | Peak (Y z) x s (M^2) (d/4)} ⊆ ⋃ p ∈ U ×ˢ U, E p := by
    rintro z ⟨⟨p,q⟩,hp,hq,hl⟩
    obtain ⟨u,hu,hu'⟩ := h p hp
    obtain ⟨v,hv,hv'⟩ := h q hq
    refine mem_iUnion₂.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,?_⟩
    change d/8 < s^4*‖Y z (u,v)‖
    have h₀ := (hy z p q u v (hu'.trans hr) (hv'.trans hr)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hu' hs.le)
        (div_le_div_of_nonneg_right hv' hs.le)) hD)
    have h₁ : D*(s/M^2/s+s/M^2/s) ≤ d/8 := by
      exact (le_of_eq (show D*(s/M^2/s+s/M^2/s) = (16*D/M^2)/8 by field_simp; ring)).trans
        (div_le_div_of_nonneg_right hd (by norm_num))
    have h₂ := mul_le_mul_of_nonneg_left (norm_sub_norm_le (Y z (p,q)) (Y z (u,v)))
      (pow_nonneg hs.le 4)
    linarith only [hl,h₂,h₀.trans h₁]
  refine (measureReal_mono hh).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (g:=fun _ => 1/M^51) (fun p _ => hp p.1 p.2)).trans ?_))
  rw [Finset.sum_const,Finset.card_product,nsmul_eq_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hU)
    (show 0 ≤ 1/M^51 by positivity)).trans_eq (by field_simp; ring)


end Critical.Shield.Spatial.Quartic
