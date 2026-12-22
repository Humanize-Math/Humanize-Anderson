import Critical.SpatialRestartTiltTwo
import Critical.SpatialRestartTiltBands
import Critical.SpatialRestartTiltThree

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
open Warm
open TwoLoop.Return.Difference.Fourth (character)
local notation "χ" => compactTorusCharacter 1
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
variable {m w : I} {A C : ℝ} {U : Tap → Slot Ω}
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024

variable {G T : ℝ}

def bend (x y z : Column) := x+y-(2:ℕ) • z

def Second (μ : Measure Ω) (V : Channels Ω) (s P Q : ℝ) :=
  ∀ k i j l m : I, Shape k i j l m →
    let b := bend (port μ V i j l m) (port μ V (-i) (-j) (-l) (-m)) (port μ V 0 0 0 0)
    shade s k*‖b.1‖ ≤ 146*(s*frequency k)*P ∧
    shade s k*‖b.2‖ ≤ 146*(s*frequency k)*Q

def Third (μ : Measure Ω) (V : Channels Ω) (s P Q : ℝ) :=
  ∀ k i j l m : I, Shape k i j l m → ∀ w : I,
    let b := bend (elbow μ V i j l m w) (elbow μ V (-i) (-j) (-l) (-m) w)
      (elbow μ V 0 0 0 0 w)
    shade s w*(shade s k*‖b.1‖) ≤ 146*(s*frequency k)*(P*s) ∧
    shade s w*(shade s k*‖b.2‖) ≤ 146*(s*frequency k)*(Q*s)

theorem second [IsFiniteMeasure μ] (hx : Line μ U) (hv : bands U = slots s V)
    (hc : Warm.CellBudget s r C) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (h₁ : Two s r G (fun a b => pair μ (U a).value (U b).value))
    (h₂ : Two s r T (fun a b => d2 μ (U a) (U b))) :
    Second μ V s (overhead C r*G) (overhead C r*T) := by
  intro k i j l m h b
  have hp := pair_move h₁ hc hx.plain_pair h
  have hq := pair_move h₂ hc hx.variational_pair h
  have hz : port μ (bands U) 0 0 0 0 = port μ V 0 0 0 0 := by
    rw [hv,warm_port (Shape.row 0),shade_nil,Complex.ofReal_one,one_smul]
  have hw (d : ℝ) (hd : 0 ≤ d) := mul_le_mul_of_nonneg_right
    (hc.powers (n:=3) (by decide)) hd
  have h₀ : ‖(port μ (bands U) 0 0 0 0).1‖ ≤ overhead C r*G :=
    read_bound (mul_nonneg (zero_le_one.trans hc.one) hG)
      (((hx.ordinary₂ hx (0,0) (0,0)).trans (h₁.size_bound hc)).trans
        (ENNReal.ofReal_le_ofReal (hw G hG)))
  have h₀' : ‖(port μ (bands U) 0 0 0 0).2‖ ≤ overhead C r*T :=
    read_bound (mul_nonneg (zero_le_one.trans hc.one) hT)
      (((hx.couple hx (0,0) (0,0)).trans (h₂.size_bound hc)).trans
        (ENNReal.ofReal_le_ofReal (hw T hT)))
  rw [hz] at h₀ h₀'
  have hm := warm_port h μ s V
  have hn := warm_port h.neg μ s V
  rw [← hv] at hm hn
  change ‖(port μ (bands U) i j l m).1 + (port μ (bands U) (-i) (-j) (-l) (-m)).1 -
    2*(port μ (bands U) 0 0 0 0).1‖ ≤ _ at hp
  change ‖(port μ (bands U) i j l m).2 + (port μ (bands U) (-i) (-j) (-l) (-m)).2 -
    2*(port μ (bands U) 0 0 0 0).2‖ ≤ _ at hq
  rw [hm,hn,hz] at hp hq
  simp only [b,bend,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,two_smul,← two_mul]
  constructor
  · simpa only [one_mul] using unshade (k:=k)
      (x:=(port μ V i j l m).1) (y:=(port μ V (-i) (-j) (-l) (-m)).1)
      hc.positive.le zero_le_one ((one_mul _).trans_le h₀)
        (by simp only [Complex.ofReal_one,one_mul];exact hp)
  simpa only [one_mul] using unshade (k:=k)
    (x:=(port μ V i j l m).2) (y:=(port μ V (-i) (-j) (-l) (-m)).2)
    hc.positive.le zero_le_one ((one_mul _).trans_le h₀')
      (by simp only [Complex.ofReal_one,one_mul];exact hq)

theorem third [IsFiniteMeasure μ] (hx : Line μ U) (hv : bands U = slots s V)
    (hc : Warm.CellBudget s r C) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (h₁ : Three s r G (fun a b c => triple μ (U a).value (U b).value (U c).value))
    (h₂ : Three s r T (fun a b c => d3 μ (U a) (U b) (U c))) :
    Third μ V s (overhead C r*G) (overhead C r*T) := by
  intro k i j l m h w b
  have hp := triple_move h₁ hc (ordinary_span hx) h w
  have hq := triple_move h₂ hc (marked_span hx) h w
  have hz : elbow μ (bands U) 0 0 0 0 w = (shade s w:ℂ) • elbow μ V 0 0 0 0 w := by
    rw [hv,warm_elbow (Shape.row 0),shade_nil,Complex.ofReal_one,one_smul]
  have hw (d : ℝ) (hd : 0 ≤ d) := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hc.powers (n:=5) (by decide)) hd) hc.positive.le
  have h₀ : ‖(elbow μ (bands U) 0 0 0 0 w).1‖ ≤ overhead C r*G*s :=
    read_bound (mul_nonneg (mul_nonneg (zero_le_one.trans hc.one) hG) hc.positive.le)
      (((hx.ordinary₃ hx hx (0,0) (0,w) (w,0)).trans (h₁.size_bound hc)).trans
        (ENNReal.ofReal_le_ofReal (hw G hG)))
  have h₀' : ‖(elbow μ (bands U) 0 0 0 0 w).2‖ ≤ overhead C r*T*s :=
    read_bound (mul_nonneg (mul_nonneg (zero_le_one.trans hc.one) hT) hc.positive.le)
      (((hx.triplet hx hx (0,0) (0,w) (w,0)).trans (h₂.size_bound hc)).trans
        (ENNReal.ofReal_le_ofReal (hw T hT)))
  simp only [hz,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (shade_pos _ _).le] at h₀ h₀'
  have hm := warm_elbow h μ s V w
  have hn := warm_elbow h.neg μ s V w
  rw [← hv] at hm hn
  change ‖(elbow μ (bands U) i j l m w).1 + (elbow μ (bands U) (-i) (-j) (-l) (-m) w).1 -
    2*(elbow μ (bands U) 0 0 0 0 w).1‖ ≤ _ at hp
  change ‖(elbow μ (bands U) i j l m w).2 + (elbow μ (bands U) (-i) (-j) (-l) (-m) w).2 -
    2*(elbow μ (bands U) 0 0 0 0 w).2‖ ≤ _ at hq
  rw [hm,hn,hz] at hp hq
  simp only [b,bend,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,two_smul,← two_mul]
  exact ⟨unshade hc.positive.le (shade_pos _ _).le h₀ hp,
    unshade hc.positive.le (shade_pos _ _).le h₀' hq⟩

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

