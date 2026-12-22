import Critical.TangentFlowDiagonal


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowAgreementFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! Change of versions for a measurable representative of the tested
operator. This will allow directional derivatives of the samples to be
chosen only almost everywhere on the good set. -/

variable {U V : Channels Ω} {X Y Z R X' Y' Z' R' : Slot Ω}

structure Same (μ : Measure Ω) (X Y : Slot Ω) : Prop where
  left : X.value =ᵐ[μ] Y.value
  right : X.tangent =ᵐ[μ] Y.tangent

theorem same_avg {X Y : Random Ω} (h : X =ᵐ[μ] Y) : avg μ X = avg μ Y :=
  integral_congr_ae h

theorem same_mul {X Y X' Y' : Random Ω} (hx : X =ᵐ[μ] X') (hy : Y =ᵐ[μ] Y') :
    X*Y =ᵐ[μ] X'*Y' := hx.mul hy

theorem same_pair {X Y X' Y' : Random Ω} (hx : X =ᵐ[μ] X') (hy : Y =ᵐ[μ] Y') :
    pair μ X Y = pair μ X' Y' := by
  rw [pair,pair,same_avg (same_mul hx hy),same_avg hx,same_avg hy]

theorem same_triple {X Y Z X' Y' Z' : Random Ω} (hx : X =ᵐ[μ] X') (hy : Y =ᵐ[μ] Y')
    (hz : Z =ᵐ[μ] Z') : triple μ X Y Z = triple μ X' Y' Z' := by
  rw [triple,triple,same_avg (same_mul (same_mul hx hy) hz),same_avg (same_mul hx hy),
    same_avg (same_mul hx hz),same_avg (same_mul hy hz),same_avg hx,same_avg hy,same_avg hz]

theorem Same.second (hx : Same μ X X') (hy : Same μ Y Y') :
    d2 μ X Y = d2 μ X' Y' := by
  rw [d2,d2,same_pair hx.right hy.left,same_pair hx.left hy.right]

theorem Same.third (hx : Same μ X X') (hy : Same μ Y Y') (hz : Same μ Z Z') :
    d3 μ X Y Z = d3 μ X' Y' Z' := by
  rw [d3,d3,same_triple hx.right hy.left hz.left,same_triple hx.left hy.right hz.left,
    same_triple hx.left hy.left hz.right]

theorem Same.binary (hx : Same μ X X') (hy : Same μ Y Y') (hz : Same μ Z Z') :
    source2 μ X Y Z = source2 μ X' Y' Z' := by
  rw [source2,source2,same_pair hx.right (same_mul hy.left hz.left),
    same_pair hx.left (same_mul hy.right hz.left),same_pair hx.left (same_mul hy.left hz.right)]

theorem Same.ternary (hx : Same μ X X') (hy : Same μ Y Y') (hz : Same μ Z Z')
    (hr : Same μ R R') :
    source3 μ X Y Z R = source3 μ X' Y' Z' R' := by
  rw [source3,source3,same_triple hx.right hy.left (same_mul hz.left hr.left),
    same_triple hx.left hy.right (same_mul hz.left hr.left),
    same_triple hx.left hy.left (same_mul hz.right hr.left),
    same_triple hx.left hy.left (same_mul hz.left hr.right)]

def Version (μ : Measure Ω) (U V : Channels Ω) := ∀ i j, Same μ (U i j) (V i j)

theorem Version.cov (h : Version μ U V) : variance μ U = variance μ V :=
  (h 0 0).second (h 0 0)

theorem Version.cubic (h : Version μ U V) (k) : third μ U k = third μ V k :=
  (h 0 0).third (h 0 k) (h k 0)

theorem Version.link (h : Version μ U V) :
    connected μ a t U = connected μ a t V := by
  refine tsum_congr fun l => ?_
  rw [varianceSource,varianceSource,(h 0 0).binary (h 0 l) (h l 0)]

theorem Version.split (h : Version μ U V) (k) :
    transport μ a t U k = transport μ a t V k := by
  refine tsum_congr fun l => ?_
  rw [thirdSource,thirdSource,(h 0 k).ternary (h k 0) (h 0 l) (h l 0),
    (h 0 0).ternary (h k 0) (h 0 l) (h l k),
    (h 0 0).ternary (h 0 k) (h k l) (h l 0)]


end Critical.Tangent.Cubic
