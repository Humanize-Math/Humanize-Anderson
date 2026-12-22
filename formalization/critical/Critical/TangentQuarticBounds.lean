import Critical.TangentQuarticTarget
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticBoundsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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




def cells (s : ℝ) : ℕ := ⌈1/s⌉₊

def paint (M : ℝ) : ℕ := ⌈8*M^8⌉₊

theorem cover_bounds (hM : 512 ≤ M) (hs : 0 < s) (hu : s ≤ 1) (hl : Real.exp (-3*M) ≤ s) :
    0 < cells s ∧ 1/(cells s:ℝ) ≤ s ∧ 4*(M^8*s) ≤ (paint M:ℝ)/(cells s:ℝ) ∧
    (cells s:ℝ) ≤ Real.exp (5*M) ∧ (((2*paint M+1)^4:ℕ):ℝ) ≤ M^40 := by
  have hm : 1 ≤ M := by linarith
  have hn : 0 < cells s := Nat.ceil_pos.mpr (by positivity)
  have he : (cells s:ℝ) ≤ 2/s := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/s)).le.trans ?_
    field_simp
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have h₁ : 1/(cells s:ℝ) ≤ s := (div_le_iff₀ (by positivity)).mpr
    ((div_le_iff₀ hs).mp (Nat.le_ceil (1/s)) |>.trans_eq (mul_comm _ _))
  refine ⟨hn,h₁,?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4*(M^8*s)*(2/s) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 8*M^8 := by field_simp; ring
      _ ≤ _ := Nat.le_ceil _
  · refine he.trans ((div_le_iff₀ hs).mpr ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
    rw [←Real.exp_add]
    linarith only [Real.add_one_le_exp (5*M + -3*M),hm]
  · have hb : (paint M:ℝ) < 8*M^8+1 := Nat.ceil_lt_add_one (by positivity)
    have hg : 2*(paint M:ℝ)+1 ≤ M^10 := by
      calc
        _ ≤ 19*M^8 := by linarith only [hb,one_le_pow₀ (n:=8) hm]
        _ ≤ M^2*M^8 := mul_le_mul_of_nonneg_right (by nlinarith only [hM]) (by positivity)
        _ = _ := by ring
    push_cast
    simpa only [←pow_mul] using pow_le_pow_left₀ (by positivity) hg 4

theorem exp_dominate (Z : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {s : ℝ}, 0 < s → s ≤ 1 → Real.exp (-3*M) ≤ s →
      (cells s:ℝ)^4*(((2*paint M+1)^4:ℕ)*Real.exp (-(M^60)*(1/M^50))) ≤
        Real.exp (-10*(Z*M)) := by
  filter_upwards [eventually_ge_atTop (512:ℝ),eventually_ge_atTop (60+10*Z)] with M hM h
  have hm : 0 < M := by linarith
  have hu : 60+10*Z ≤ M^9 := h.trans (le_self_pow₀ (by linarith) (by norm_num))
  intro s hs hs' ht
  obtain ⟨_,_,_,hn,hb⟩ := cover_bounds hM hs hs' ht
  have he : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  rw [show -(M^60)*(1/M^50) = -(M^10) by field_simp; ring]
  calc
    _ ≤ Real.exp (5*M)^4 * (Real.exp M ^40 * Real.exp (-(M^10))) := by
      have hh := hb.trans (pow_le_pow_left₀ hm.le he _)
      gcongr
    _ = Real.exp (60*M-M^10) := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ _ := by
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hu hm.le]

theorem budget (hσ : 0 < σ) {G₁ : ℝ} (hG : 0 ≤ G₁) (Z ξ : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ {b : ℕ}, (b:ℝ) ≤ M^40 →
      Z^4*((M^(-1/2+σ))^4*G₁ + Real.exp (ξ/6) * (2*(1/M^10)*G₁+b*(1/M^50))) ≤
        M^(-2+5*σ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop hσ).eventually
    (eventually_ge_atTop (Z^4*(G₁+Real.exp (ξ/6)*(2*G₁+1))))] with M hm h
  have hM : 0 < M := by linarith
  intro b hb
  have hh : (b:ℝ)*(1/M^50) ≤ 1/M^10 := by
    exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 1/M^50)).trans_eq (by field_simp; ring)
  have hs : (M^(-1/2+σ))^4 = M^(-2+4*σ) := by
    rw [←Real.rpow_mul_natCast hM.le]
    congr 1
    push_cast
    ring
  have hd : 1/M^10 ≤ M^(-2+4*σ) := by
    rw [one_div,← Real.rpow_natCast]
    rw [←Real.rpow_neg hM.le]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num; linarith)
  rw [hs]
  calc
    _ ≤ Z^4*(M^(-2+4*σ)*G₁ + Real.exp (ξ/6) *
      (2*M^(-2+4*σ)*G₁+M^(-2+4*σ))) := by
        have := hh.trans hd
        gcongr
    _ = Z^4*(G₁+Real.exp (ξ/6)*(2*G₁+1))*M^(-2+4*σ) := by ring
    _ ≤ M^σ*M^(-2+4*σ) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = M^(-2+5*σ) := by rw [←Real.rpow_add hM]; congr 1; ring


end Critical.Shield.Spatial.Quartic
