import Critical.TransitArcScalarTemplates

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


def Products (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (t σ : ℝ) (L : Coordinates.Kinetic) (D : ℝ) : Prop :=
  let b := base μ V
  let v := mark μ V σ
  |contact μ a V t + 8*continuum*b^2| ≤ D ∧
  |contactMark μ a V t σ + 16*continuum*b*v - 3*trMark L*continuum*b^2| ≤ D

def Triples (μ : Measure Ω) (V : Channels Ω) (N σ r t : ℝ) (L : Coordinates.Kinetic) : Prop :=
  let b := base μ V
  let v := mark μ V σ
  let s := radiusTime t
  let D := 4*cornerCost N r t 111
  (∀ k, ‖triangle μ V 0 0 k - (template b s k : ℂ)‖ ≤ D*weight s k) ∧
  (∀ k, ‖variation μ V 0 0 k - (σ:ℂ)*templateMark b v s L k‖ ≤ σ*(D*weight s k))

theorem Triples.splits (h : Triples μ V N σ r t L)
    (hn : Wide N) (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (ha : NearHeat a (4*(H)/N))
    (hb : |base μ V| ≤ 1/(H)^99) (hv : |mark μ V σ| ≤ 1/(H)^25)
    (hm : Products μ a V t σ L (residual N r t/8)) :
    Splits μ a V t σ L (residual N r t/8) := by
  let b := base μ V
  let v := mark μ V σ
  let u := radiusTime t
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : 0 ≤ 4*cornerCost N r t 111 := by unfold cornerCost;positivity
  have hd : 0 ≤ 4*(H)/N := by positivity
  have h₀ (k : I) := template_price hn (pos t) hL hb hv k
  obtain ⟨hl,hr⟩ := h
  refine ⟨hm.1,hm.2,?_,?_⟩
  · intro T
    have hc := join_compare (F:=triangle μ V) (G:=template b u) zero_lt_one
      (fun k => by simpa only [Complex.ofReal_one,one_mul] using hl k)
      (fun k => (h₀ k).1) hw (by positivity) T (ha.total hd t T)
    refine le_trans (le_of_eq ?_) (hc.trans (join_price hn r t))
    refine Finset.sum_congr rfl fun k _ => ?_
    change |join a t (triangle μ V) k - b^2 * weightedSix u k| = _
    rw [div_one,weightedSix,main,template]
    congr 2
    ring
  intro T
  have hc := join_compare (F:=variation μ V) (G:=templateMark b v u L) hs hr
    (fun k => (h₀ k).2) hw (by positivity) T (ha.total hd t T)
  refine le_trans (le_of_eq ?_) (hc.trans (join_price hn r t))
  refine Finset.sum_congr rfl fun k _ => ?_
  change |join a t (variation μ V) k/σ - (2*b*v*weightedSix u k+b^2*insertedSix L u k)| = _
  rw [weightedSix,insertedSix,main,templateMark]
  congr 2
  ring

end Critical.Tangent.Cubic.Feed.Scalar
