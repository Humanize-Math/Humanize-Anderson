import PaperAlignment.CommonPhiGap

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact Alarm
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

namespace Phi

/-- The existing mesh width already implies the anisotropic heat-tail price. -/
theorem ready (a : Gauge W φ m B n) : Price q.setup (⌊n⌋₊:ℝ) := by
  let s := q.setup
  let u := (⌊n⌋₊:ℝ)
  have hu : 0 < u := a.rolling_good.2.1.1
  have hK : 4 ≤ s.loss.K := by
    have hg := s.ratio
    have hp := Real.log_pos (show (1:ℝ) < 1+s.g by linarith only [hg])
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+s.g by positivity)
    have h₃ : 3 ≤ 6/Real.log (1+s.g) := (le_div_iff₀ hp).mpr
      (by linarith only [hh,s.step,s.small])
    linarith only [s.capacity,h₃]
  have hM : 1536 ≤ 64*s.M := by linarith only [s.amp]
  have hw : u^2 ≥ s.loss.K*n*(64*s.M) := by
    have h : s.loss.K*n*(64*s.M/u^2) ≤ 1 := a.width.loss
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hu),one_mul] at h
    exact h
  have hl : 6144 ≤ u := by
    apply le_of_mul_le_mul_right _ hu
    rw [← sq u]
    have hn : u ≤ n := Nat.floor_le a.pos.le
    calc
      6144*u = 4*u*1536 := by ring
      _ ≤ s.loss.K*n*(64*s.M) := mul_le_mul
        (mul_le_mul hK hn hu.le (by linarith only [hK])) hM (by norm_num)
        (mul_nonneg (by linarith only [hK]) a.pos.le)
      _ ≤ _ := hw
  have hh : Real.exp (-(u^2)/12800) ≤ 12800/u^2 := by
    rw [neg_div,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hu)]
    linarith only [Real.add_one_le_exp (u^2/12800)]
  have he : 1/u^2+loss u ≤ 102401/u^2 := by
    have ht := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)
    rw [← mul_div_assoc] at ht
    refine (add_le_add le_rfl ht).trans_eq ?_
    rw [← add_div]
    norm_num
  have hp : 0 ≤ 1/u^2+loss u := by unfold loss; positivity
  have hb : 5120 ≤ 10*q.setup.δ*u^2 := a.rolling_good.2.1.2.1
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he 2)
    (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (sq_pos_of_pos hu)),sq (u^2),
    ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (sq_nonneg u))
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6144) hl 2
  linarith only [hs]

#print axioms ready
end Phi

namespace Allowed
variable (h : Allowed a L x) (hₐ : matrixCube Gₐ (1/8))

theorem phiLower {j : ℕ} (hj : j ≤ a.grid.k) (z : Space Ω) {t : ℝ}
    (ht : a.grid.t j ≤ t) (hu : t ≤ (1+10*q.setup.δ/2)*a.grid.t j) :
    Screen.Lower (matrixHeat Gₐ hₐ) (Screen.form (((h.phiStrip hₐ).pre j).A z)) t
      (10*q.setup.δ) := by
  let f := m.rawRule W a.grid (matrixHeat Gₐ hₐ) ⌊n⌋₊
  let e := Phi.evolution f a.grid hₐ a.rolling_good.2.1.1 h.base z h.standard
    (h.bounded_input z) a.rolling_good (Phi.ready a) (h.phi_geometry hₐ z)
  exact e.at_radius hj ht hu

def phiView {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j) :
    Exposure (Space Ω) hₐ s (10*q.setup.δ) where
  bare := (h.phiStrip hₐ).pre j
  pos := mul_pos (by norm_num) q.setup.pos
  lower z := by
    let e := a.grid.onArc hj hs
    have hh := h.phiLower hₐ hj z (t := time (- -s)) e.before e.after
    rw [neg_neg] at hh
    exact hh

theorem phiSymbol (j : ℕ) : ∃ hG : matrixCube (G x) (1/8),
    ((h.phiStrip hₐ).pre j).ref.D = (matrixKinetic (G x) hG).D := by
  have he : h.data.G = G x := (values h.pos x h.inside).2.2
  rw [← he]
  exact ⟨h.cube,congrArg Kinetic.D
    (Phi.principal (m.rawRule W a.grid (matrixHeat Gₐ hₐ) (⌊n⌋₊:ℝ)) a.grid hₐ
      a.rolling_good.2.1.1 h.base j)⟩

#print axioms phiLower
#print axioms phiSymbol
end Allowed
end Critical.Shield.Prescribed
