import Critical.TransitArcScalarMassFee
import Critical.TransitArcScalarMassModel

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}

theorem trace_product (D : Coordinates.Kinetic) (b : ℝ) :
    |3/8*trMark D*continuum*b| ≤ 2*‖D‖*|b| := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/8)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (trMark_le D) (by norm_num : (0:ℝ) ≤ 3/8))
    continuum_price (abs_nonneg _) (by positivity)).trans ?_
  linarith only [norm_nonneg D]

theorem model_change {b' v' : ℝ} {D : Coordinates.Kinetic}
    (hn : Wide N) (hl : ‖L‖ ≤ 1) (hb : |b| ≤ 1/(H)^99)
    (hu : |b' - b| ≤ 1/N^9) (hv : |v'-v| ≤ 1/N^9) :
    |massModel b' - massModel b| ≤ Real.exp (-f*N/64)+256/N^9 ∧
    |massTilt b' v' L - massTilt b v D| ≤
      (Real.exp (-f*N/64)+256/N^9) + 2*(1/(H)^99)*‖L-D‖ := by
  have hp := zero_lt_one.trans_le hn.1
  have hx : 3*(1/N^9) ≤ Real.exp (-f*N/64)+256/N^9 := by
    refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  constructor
  · rw [massModel,massModel,← mul_sub]
    exact (mass_model_price _).trans (hu.trans ((le_mul_of_one_le_left
      (by positivity : 0 ≤ 1/N^9) (by norm_num : (1:ℝ) ≤ 3)).trans hx))
  rw [show massTilt b' v' L - massTilt b v D = massTilt (b'-b) (v'-v) L -
    3/8*trMark (L-D)*continuum*b by rw [trMark_subtract]; unfold massTilt; ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (mass_tilt_price hl _ _).trans (le_trans (by linarith only [hu,hv]) hx)
  exact (trace_product _ _).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*‖L-D‖)).trans_eq (by ring))

def expectedMass (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (n : ℕ) (u : ℝ) :=
  massModel (base μ (U n u))

def expectedTilt (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (σ : ℝ) (n : ℕ) (u : ℝ) :=
  massTilt (base μ (U n u)) (mark μ (U n u) σ) (actualAxis μ U σ n u)

theorem Comparison.model_changes (h : Comparison μ U tick a₀ m N σ r y f)
    (hq : Directions (actualAxis μ U σ) tick a₀ m N r y) :
    jumps tick (expectedMass μ U) a₀ m ≤ 1/(H)^175 ∧
    jumps tick (expectedTilt μ U σ) a₀ m ≤ 1/(H)^114 := by
  let Q := actualAxis μ U σ
  have hn := h.wide
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hc := small_fees hn h.tiny h.count
  have hd (n : ℕ) (hn' : n ∈ Finset.Ico a₀ m) :
      let z := tick (n+1)
      ‖expectedMass μ U (n+1) z - expectedMass μ U n z‖ ≤ Real.exp (-f*N/64)+256/N^9 ∧
      ‖expectedTilt μ U σ (n+1) z - expectedTilt μ U σ n z‖ ≤
        (Real.exp (-f*N/64)+256/N^9) + 2*(1/(H)^99)*‖Q (n+1) z-Q n z‖ := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn'
    have hz : tick (n+1) ∈ Icc r y :=
      ⟨h.first.2.trans (h.mono (Nat.succ_le_succ hl)),(h.mono hu).trans h.last.1⟩
    have hL := hq.small (n+1) ⟨hl.trans (Nat.le_succ n),hu⟩ _
      (left_mem_Icc.mpr (h.mono (Nat.le_succ (n+1)))) hz
    have hb := (h.size n ⟨hl,hu.le⟩ _
      (right_mem_Icc.mpr (h.mono (Nat.le_succ n))) hz).1
    obtain ⟨hb',hv⟩ := h.change n ⟨hl,hu⟩
    dsimp only
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact model_change hn hL hb hb' hv
  constructor
  · exact (Finset.sum_le_sum fun n hn' => (hd n hn').1).trans
      (hc.trans (cheaper hn (by decide)))
  refine (Finset.sum_le_sum fun n hn' => (hd n hn').2).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hj : jumps tick Q a₀ m ≤ 1/N := hq.changes
  refine (add_le_add hc (mul_le_mul_of_nonneg_left hj
    (by positivity : 0 ≤ 2*(1/(H)^99)))).trans ?_
  have he : 1/(H)^99 * (1/N) = 1/(H)^199 := by
    rw [one_div_mul_one_div,show (H)^199 = (H)^99*(H)^100 by rw [← pow_add],hundred hp]
  rw [mul_assoc,he]
  have hb : 3*(1/(H)^115) ≤ 1/(H)^114 := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [hn.2.1] : 3 ≤ H)
      (by positivity : 0 ≤ 1/(H)^115)).trans_eq ?_
    field_simp
    ring
  linarith only [hb,cheaper hn (by decide : 115 ≤ 200),cheaper hn (by decide : 115 ≤ 199)]

end Critical.Tangent.Cubic.Feed.Scalar
