import Critical.TransitFlatIdentity
import Critical.TransitFlatStart
import Critical.TransitLevelFree
import Critical.OriginFieldRamp
import Critical.OriginJetPlate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatActive : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

variable {D' ζ V E : ℝ}

local notation "Input" => ℝ × State × State
namespace Gauge


open Tangent Tangent.Match Tangent.Radii
variable {θ C : ℝ} {g : Gauge W φ m B A} {hu : β ≤ 1/100000000}

theorem plate_at_base (hx : Trajectory.Body.Safe β J A x) :
    (-A,x,(0:State)) ∈ Plate β (J/2) A := by
  refine ⟨(neg_neg A).ge,(neg_neg A).le.trans (Nat.lt_floor_add_one A).le,?_⟩
  change Trajectory.Body.Safe β (2*(J/2)) (- -A) x
  rwa [neg_neg,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem active_at_base (hi : Interior (g.sample x) P R u)
    (hx : Trajectory.Body.Safe β J A x) (h : g.Room (-A,x,0)) (hn : 1 ≤ A)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hj : j ≤ g.grid.k) : h.Activation j (Real.exp (-β*A)) := by
  refine h.earlier_safe (plate_at_base hx) hn ht
    (congrArg (fun z : ℝ => ⌊z⌋₊) (neg_neg A)) hj ?_
  have he {t : ℝ} (ht : 0 < t) (ha : t = A) :
      g.fixedCourse ht x = g.sample x := by
    subst t
    exact g.fixed_at_base x
  rw [he h.pos (neg_neg A)]
  have hk : g.grid.k = (g.sample x).r.k := (g.mesh_indices x).1
  exact fun l hl => hi.trusted l (hl.trans_le (hj.trans_eq hk))

theorem FirstStationary.on_level (hf : FirstStationary W φ m B (J/2) N C hu)
    (hi : Interior (g.sample x) P R u)
    (hx : Trajectory.Body.Safe β J A x) (fr : g.FreeLevel x)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (p : Fit N A θ) (e : Bounds) :
    let hw := fr.around
    let h := hw.self_of_nhds
    let r := g.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    StationaryStart ((g.measurements p hu hw e).m 0)
      (r.firstNorm h σ) (Shot.firstFourth (r.pairedSymbol h hw σ) σ) x.2.1 C := by
  intro hw h r σ
  have hp := plate_at_base hx
  have he : h.data.g = x.2.1 := (values h.pos x h.inside).2.1
  have hq := (h.plate_strength hp p).2.1
  rw [he] at hq
  have hb : x.2.1^2*N ≤ 64 :=
    (mul_le_mul_of_nonneg_left p.low (sq_nonneg _)).trans ((le_div_iff₀ g.pos).mp hq)
  have hy : Real.log σ ≤ -β*A := (first_early p).trans (by
    linarith only [mul_le_mul_of_nonneg_right hu g.pos.le,g.pos])
  refine hf hw p hp (h.data.g_positive.trans_eq he) hb
    (active_at_base hi hx h (p.positive.le.trans p.low) ht r.bound) ?_ e
  refine (fr.rare r hy h).trans (Real.exp_le_exp.mpr ?_)
  have hc : 1 ≤ crudePrice m + 2 := by linarith only [crudePrice_ge m,abs_nonneg m.badRate]
  linarith only [mul_le_mul_of_nonneg_right hc g.pos.le]

end Gauge
end Critical.Shield.Method.Vary
