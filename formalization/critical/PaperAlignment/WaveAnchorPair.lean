import PaperAlignment.WaveAnchorRead
import PaperAlignment.WaveAnchorBudget
import PaperAlignment.WaveAnchorNative

/-! The comparison applies to arbitrary physical principal matrices in
the identity cube. No symmetry of the physical law under permutations
or rotations of the coordinate axes is needed. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorPairVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

variable {γ A T E X R : ℝ} (hb : β ≤ 1)

def pairCost (β C γ A T d X R : ℝ) (k : Grid 4) :=
  Real.exp (4*frequency k)*(scaleCost k * collarPrice (4*C) γ A T R)
   + ratioCharge k*d^4*(Real.exp (4*frequency k)*collarPrice C γ A T X + readCharge β k*d^4)
   + shiftCharge β k*(d^4)^2

theorem pair_direction (P : ProbabilityMeasure Ω) (hp : p.G = 1)
    (hv : v.heat = y.a) (hv' : v.G = G₀) (hG : matrixCube G₀ (1/8))
    (ha : y.a.ω = matrixSymbol G₀) (hC : 0 ≤ C) (h : AllShort y w C γ)
    (h' : AllShort (vacant y hb) w C γ) (hw : 0 < w) (ht : y.S = w^2) (hs : y.S ≤ 1)
    (hT : 0 < T) (hc : Collar γ A) (hX : 0 < X) (hR : 0 < R)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hm : matrixCube G₀ (d^4))
    (he : Arc.Convolution w E)
    (hf : Arc.Entries (supply P) 2 (show 0 < y.S/16 from div_pos y.positive (by norm_num)) w y.field D)
    (hr : ∀ z, PreservesReal (p.changed.field z))
    (hx : E*D^2 ≤ X^2) (hz : residuePrice β d*(E*D^2) ≤ R^2) (k : Grid 4) :
    |(∫ z, p.diagGap k z ∂supply P) -
      (matrixSymbol G₀ k - matrixSymbol 1 k + difference (diagonalMean P y) k)| ≤
        pairCost β C γ A T d X R k := by
  have hd' (i j) : |G₀ i j - p.G i j| ≤ d^4 := by rw [hp]; exact hm i j
  have hd'' (i j) : |p.G i j - v.G i j| ≤ d^4 := by rw [hv',abs_sub_comm]; exact hd' i j
  have ht' : 0 < y.S/16 := div_pos y.positive (by norm_num)
  have hn := native_square v hv hG ha ht' P hw he hf ((h v).bounded.mixed hC)
  have hn' := residual_average p v hb hv hG ha hd hd' hv' hs ht' P hw he hf
  have h₀ : |projectedChange P p v hb k| ≤
      Real.exp (4*frequency k)*(scaleCost k * collarPrice (4*C) γ A T R) := by
    refine projected_bound p v hb P hG ha hC h h' hw ht hs hT hR hc
      (residual_mixed p v hb hs hd'') (hn'.trans ?_) k
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ w^4))
    rw [ht]
    apply le_of_eq
    rw [div_pow]
    field_simp
    ring
  have h₁ : |y.S * diagonalMean P v.changed k| ≤
      Real.exp (4*frequency k)*collarPrice C γ A T X := by
    refine native_incident_bound v P hG ha hC h hw ht hs hT hX hc (hn.trans ?_) k
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ w^4))
    rw [ht]
    apply le_of_eq
    rw [div_pow]
    field_simp
    ring
  have h₂ := (read_bound p v P ha hG hs (by positivity) hd'' (h p).bounded
    (h v).bounded k).trans (add_le_add h₁ le_rfl)
  refine (shift_cost p v hb P hp hv ha hm hs (by positivity) (pow_le_one₀ hd hu)
    (h p).bounded (h' (vacantRef p hb)).bounded hr k).trans ?_
  exact add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (ratioCharge_nonneg _) (by positivity)))) le_rfl

theorem pair_tensor (P : ProbabilityMeasure Ω) (hp : p.G = 1)
    (hG : matrixCube G₀ (1/8)) (ha : y.a = matrixHeat G₀ hG)
    (hsy : ∀ i j, G₀ i j = G₀ j i) (hC : 0 ≤ C) (h : AllShort y w C γ)
    (h' : AllShort (vacant y hb) w C γ) (hw : 0 < w) (ht : y.S = w^2) (hs : y.S ≤ 1)
    (hT : 0 < T) (hc : Collar γ A) (hX : 0 < X) (hR : 0 < R)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hm : matrixCube G₀ (d^4))
    (he : Arc.Convolution w E)
    (hf : Arc.Entries (supply P) 2 (show 0 < y.S/16 from div_pos y.positive (by norm_num)) w y.field D)
    (hr : ∀ z, PreservesReal (p.changed.field z))
    (hx : E*D^2 ≤ X^2) (hz : residuePrice β d*(E*D^2) ≤ R^2)
    (hk : ∀ k ∈ Waves.directions, pairCost β C γ A T d X R k ≤ B) (i j : Fin 4) :
    |p.fixedTensor (Shield.law P) i j - (G₀ + TwoLoop.Physical.matrix (diagonalMean P y)) i j| ≤ B := by
  let v : Reference y := ⟨G₀,hG,G₀,hG,ha,fun i j => by
    rw [sub_self,abs_zero];exact div_nonneg y.pos.le (by norm_num)⟩
  have ha' : y.a.ω = matrixSymbol G₀ := congrArg HeatSymbol.ω ha
  exact anchor_polarize p hsy (diagonalMean P y) (P:=P)
    (fun k hl => (pair_direction p v hb P hp ha.symm rfl hG ha' hC h h' hw ht hs hT hc hX hR hd hu
      hm he hf hr hx hz k).trans (hk k hl)) i j

end Critical.Shield.Reset.Comparison
end
