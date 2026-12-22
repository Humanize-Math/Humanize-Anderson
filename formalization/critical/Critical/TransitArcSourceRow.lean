import Critical.TransitArcJetRead
import Critical.TransitArcSourceCompare

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceRowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

variable {hu : β ≤ 1/100000000}

open Tangent
variable {b₀ : ℝ}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Room.source_row {h : g.Room (-M,b r,0)}
    (p₁ : Fit N M θ) (he : ReadingsLaw W φ m B b₀ C M)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (q₀ : g.Shot y) (hy : y ≤ -β*M)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : J ≤ M) (hM : 800 ≤ M)
    (ho : OriginAtBase W φ m B J N hu) (hmove : MovingProbes m)
    (hn : Cubic.Feed.Wide N) (het : Cubic.Feed.Early β M) (hms : MassSwitchLaw W φ m B M)
    (hy₀ : -M/100 ≤ y) (ht : y ≤ 0) (hj₀ : 0 ≤ J)
    (hd : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N)
    (hcv : let t := Tangent.Radii.radius N M θ 0
           let v := arcDirection b r l (σ • L)
           h.SourceTests t (readingVelocity t (b r).2.1 v) (σ • L) (Real.log t) y N σ)
    (hsw : ∀ n ∈ Ico (g.grid.firstFace (Real.log (Tangent.Radii.radius N M θ 0)))
        (g.grid.firstFace y), ∀ hn : n < g.grid.k,
        h.RawSwitch hn (0,arcDirection b r l (σ • L),0) σ b₀ C) :
    h.RowBalance q₀ fr.around (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) := by
  let t := Tangent.Radii.radius N M θ 0
  let v := arcDirection b r l (σ • L)
  let X := readingVelocity t (b r).2.1 v
  let p := g.scheduled p₁ hu (Nat.zero_le _)
  have hr : -3*N ≤ Real.log t := (Real.le_log_iff_exp_le (p₁.pos (Nat.zero_le _))).mpr p₁.origin.1
  have hh : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p₁).2.1
    rw [hh] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [hM]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  obtain ⟨D₁,h₀,h₁⟩ := he
  have hv : forward t (b r).2.1 X = (0,v,0) := reading_forward (p₁.pos (Nat.zero_le _)) hg v
  have hsp := jet_speed p₁ hm hs hL hl (hj.trans he') (hM.trans he')
  have hjm : Cubic.jumps g.grid.logPoint (h.kineticTrace t X)
      (g.grid.firstFace (Real.log t)) (g.grid.firstFace y) ≤ driftScale N σ := by
    refine h₁ h X hi hx fr q₀ hy hg' p₁.positive.le p₁.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hn hₙ
    rw [hv]
    exact h₀ h hₙ fr.around hg' hs.le hsp (hsw n hn hₙ)
  have hJ : ‖σ • L‖ ≤ σ := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hL
  have hstart := ho.stability hi hx fr h p₁ hs hL hm hl hj₀ hd hk
  have hfin := hcv.compare fr.around hmove hn p₁.low het hy hms hi hx p q₀ hr
    ((first_early p₁).trans hy₀) ht hJ hd hjm
  refine ⟨t,p₁.pos (Nat.zero_le _),?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (p.kineticRow h fr.around t X) _).trans
    ((add_le_add hfin hstart).trans_eq (by ring))

end Gauge
end Critical.Shield.Method.Vary
