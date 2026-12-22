import Critical.SpatialRestartTiltPhase

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
variable {m w : I}

structure Layout (k i j l m : I)  : Prop extends Shape k i j l m where
  split : ∀ F : I → ℂ, F (-k) = F k → F i + F j + F l + F m = 2*(F k+F 0)

theorem Layout.row (k : I) : Layout k 0 k k 0 :=
  ⟨Shape.row k,fun _ _ => by ring⟩
theorem Layout.left (k : I) : Layout k 0 k 0 (-k) :=
  ⟨Shape.left k,fun _ h => by rw [h];ring⟩
theorem Layout.right (k : I) : Layout k k 0 (-k) 0 :=
  ⟨Shape.right k,fun _ h => by rw [h];ring⟩
theorem Layout.offset (k : I) : Layout k 0 0 k k :=
  ⟨Shape.offset k,fun _ _ => by ring⟩
theorem Layout.reverse (h : Layout k i j l m) : Layout k (-i) (-j) (-l) (-m) := by
  refine ⟨h.toShape.neg,fun F hF => ?_⟩
  have he := h.split (fun p => F (-p)) (by simp [hF])
  simpa only [neg_zero,hF] using he

def zed (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :=
  2*(coeff a t k * Z μ V k + coeff a t 0 * Z μ V 0)

def bee (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :=
  2*(coeff a t k * Feed.B μ V k + coeff a t 0 * Feed.B μ V 0)

structure Parity (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) : Prop where
  heat : ∀ k : I, coeff a t (-k) = coeff a t k
  value : ∀ k : I, Z μ V (-k) = Z μ V k
  mark : ∀ k : I, Feed.B μ V (-k) = Feed.B μ V k

theorem poles_eq (h : Layout k i j l m) (he : Parity μ V a t) :
    poles μ V a t i j l m = cross (port μ V i j l m) (zed μ V a t k,bee μ V a t k) := by
  have hz := h.split (fun p => coeff a t p * Z μ V p) (by dsimp only; rw [he.heat,he.value])
  have hb := h.split (fun p => coeff a t p * Feed.B μ V p) (by dsimp only; rw [he.heat,he.mark])
  unfold zed bee
  rw [← hz,← hb]
  apply Prod.ext <;>
    simp only [poles,diag,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      firstColumn,smul_eq_mul,Z,Feed.B] <;> ring

def remainder (μ : Measure Ω) (V : Channels Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) :=
  fun x : Column => cross x (zed μ V a t k,bee μ V a t k)

theorem average_poles (h : Layout k i j l m) (he : Parity μ V a t) :
    poles μ V a t i j l m + poles μ V a t (-i) (-j) (-l) (-m) =
    remainder μ V a t k (port μ V i j l m + port μ V (-i) (-j) (-l) (-m)) := by
  rw [poles_eq h he,poles_eq h.reverse he]
  apply Prod.ext <;>
    simp only [remainder,cross,Prod.fst_add,Prod.snd_add] <;> ring

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

