import PaperAlignment.WaveAnchorCut
import PaperAlignment.WaveAnchorMean

/-! Fourier identification and quantitative estimate for the mean
of the four-term difference, including the two opposite frequencies. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorCosineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorCosineVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable (hb : β ≤ 1) {γ A T : ℝ}

def Collar (γ A : ℝ) : Prop :=
  ∀ {w T D C B : ℝ}, 0 < w → 0 < T → 0 < D → 0 ≤ C → 0 ≤ B →
    ∀ {F H : Pair → ℂ} {s : Pair → ℝ},
      Integrable (fun u => F u * H u) ρ → Integrable s ρ →
      (∀ u, ‖H u‖^2 ≤ s u) → (∫ u, s u ∂ρ) ≤ w^4*D^2 →
      (∀ u, ‖H u‖ ≤ C*Real.exp (-γ*(dist u.1 u.2/w))) →
      (∀ u, ‖F u‖ ≤ B*(w^2 + dist u.1 u.2^2)) →
      |(∫ u, F u * H u ∂ρ).re| ≤ B*w^6*collarPrice C γ A T D

theorem collar_exists (hγ : 0 < γ) : ∃ A, 0 ≤ A ∧ Collar γ A := collar_test hγ

def projectedChange (P : ProbabilityMeasure Ω) (p v : Reference y) (hb : β ≤ 1) (k : Grid 4) :=
  (difference (diagonalMean P p.changed) k - difference (diagonalMean P v.changed) k) -
    (difference (diagonalMean P (vacantRef p hb).changed) k -
       difference (diagonalMean P (vacantRef v hb).changed) k)

theorem residue_cosine (P : ProbabilityMeasure Ω) (hG : matrixCube G₀ (1/8))
    (ha : y.a.ω = matrixSymbol G₀) (h : AllShort y w C γ)
    (h' : AllShort (vacant y hb) w C γ) (k : Grid 4) :
    let F := fun u => cosine G₀ 1 y.S k u * residueMean P p v hb u
    Integrable F ρ ∧ (∫ u, F u ∂ρ).re =
      y.S^3*damp G₀ 1 y.S k*projectedChange P p v hb k := by
  let f := cosine G₀ 1 y.S k
  let r := y.S^3*damp G₀ 1 y.S k
  have hc {b : Contact (Space Ω) β} (q : Reference b) (hb' : b.a.ω = matrixSymbol G₀)
      (hs : b.S = y.S) (hh : AllShort b w C γ) :
      Integrable (fun u => f u * heatMean P q u) ρ ∧
        (∫ u, f u * heatMean P q u ∂ρ).re = r*difference (diagonalMean P q.changed) k := by
    have hu := (hh q).bounded.cosine_test P hG hb' k
    rw [show q.changed.S = y.S from hs] at hu
    exact hu
  obtain ⟨i₁,e₁⟩ := hc p ha rfl h
  obtain ⟨i₂,e₂⟩ := hc v ha rfl h
  obtain ⟨i₃,e₃⟩ := hc (vacantRef p hb) ha rfl h'
  obtain ⟨i₄,e₄⟩ := hc (vacantRef v hb) ha rfl h'
  change Integrable (fun u => f u * residueMean P p v hb u) ρ ∧
    (∫ u, f u * residueMean P p v hb u ∂ρ).re = r*projectedChange P p v hb k
  simp only [residueMean,mul_sub]
  refine ⟨(i₁.sub' i₂).sub' (i₃.sub' i₄),?_⟩
  rw [integral_sub (i₁.sub' i₂) (i₃.sub' i₄),integral_sub i₁ i₂,integral_sub i₃ i₄,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,e₁,e₂,e₃,e₄,projectedChange]
  ring

theorem exp_undo (hG : matrixCube G₀ (1/8)) (hs : y.S ≤ 1) (k : Grid 4)
    {x b : ℝ} (hh : |y.S^3*damp G₀ 1 y.S k*x| ≤ b*y.S^3) :
    |x| ≤ Real.exp (4*frequency k)*b := by
  have hd : Real.exp (-(4*frequency k)) ≤ damp G₀ 1 y.S k := by
    rw [damp,neg_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact (argument zero_lt_one le_rfl hG y.positive.le k).2.trans
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (frequency_nn k)) hs)
  have hd' : 0 < damp G₀ 1 y.S k := Real.exp_pos _
  rw [abs_mul,abs_of_pos (mul_pos (pow_pos y.positive _) hd'),
    mul_assoc,mul_comm b] at hh
  have h₀ := (mul_le_mul_of_nonneg_right hd (abs_nonneg x)).trans
    (le_of_mul_le_mul_left hh (pow_pos y.positive 3))
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h₀
  exact h₀

theorem projected_bound (P : ProbabilityMeasure Ω) (hG : matrixCube G₀ (1/8))
    (ha : y.a.ω = matrixSymbol G₀) (hC : 0 ≤ C) (h : AllShort y w C γ)
    (h' : AllShort (vacant y hb) w C γ) (hw : 0 < w) (ht : y.S = w^2) (hs : y.S ≤ 1)
    (hT : 0 < T) (hD : 0 < D) (hc : Collar γ A) (hf : Force.Mixed (residual p v hb) B)
    (hm : (∫ u, secondCost (supply P) (residual p v hb) u ∂ρ) ≤ w^4*D^2) (k : Grid 4) :
    |projectedChange P p v hb k| ≤
      Real.exp (4*frequency k)*(scaleCost k * collarPrice (4*C) γ A T D) := by
  obtain ⟨hi,he⟩ := residue_cosine p v hb P hG ha h h' k
  have hF (u : Pair) : ‖cosine G₀ 1 y.S k u‖ ≤ scaleCost k * (w^2 + dist u.1 u.2^2) := by
    rw [ht]
    exact cosine_bound zero_lt_one le_rfl hG (sq_nonneg _) k u
  have h₀ := hc hw hT hD (by positivity : 0 ≤ 4*C) (cost_nn k)
    (F:=cosine G₀ 1 y.S k) (H:=residueMean P p v hb) hi
    (mixed_integral hf).1 (residue_square p v hb P hf) hm
    (residue_tail p v hb P hw h h') hF
  rw [he] at h₀
  exact exp_undo hG hs k (h₀.trans_eq (by rw [ht]; ring))

end Critical.Shield.Reset.Comparison
end
