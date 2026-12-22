import Critical.TransitArcSourceRow
import Critical.TransitArcBackSwitch
import Critical.TransitArcBackTests
import Critical.TransitArcRooms

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcBackReadingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "endTime" => -β*M

def Room.BackLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b₀ C M : ℝ) :=
  ∃ D₁, Room.MatchLaw W φ m B C D₁ M ∧ Room.SwitchLaw W φ m B b₀ D₁ M ∧
    Room.SignalSwitchLaw W φ m B b₀ D₁ M

theorem Room.back_laws (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ) (hp : m.Profiles)
    (hu : β ≤ 1) :
    ∀ᶠ M in atTop, BackLaw W φ m B (β/32) C M := by
  obtain ⟨D₁,hm⟩ := match_laws W φ m B C hp
  have hb := q.beta
  have hs : 0 < β/32 := by positivity
  have hs' : 8*(β/32) < 3*β/4 := by linarith only [hb]
  filter_upwards [hm,switch_laws W φ m B D₁ hu hp hs hs',
    signal_switch_laws W φ m B D₁ hu hp hs hs'] with M he hf hg
  exact ⟨D₁,he,hf,hg⟩

theorem Room.back_row {h : g.Room (-M,b r,0)}
    (p₁ : Fit N M θ) (he : BackLaw W φ m B b₀ C M)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (q₀ : g.Shot y) (hy : y ≤ -(2*β)*M)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : J ≤ M) (hM : 800 ≤ M)
    (ho : OriginAtBase W φ m B J N hu) (hmove : MovingProbes m)
    (hn : Cubic.Feed.Wide N) (het : Cubic.Feed.Early β M) (hms : MassSwitchLaw W φ m B M)
    (hy₀ : -M/100 ≤ y) (ht : y ≤ 0) (hj₀ : 0 ≤ J)
    (hd : δ < 1/200) (hk : 64*(J+40) ≤ Tangent.Origin.root N)
    (h₀ : OrdinaryLaw W φ m B J R N) (he₀ : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hc : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (Real.exp (β/2*M)*σ))
    (hcv : let t := Tangent.Radii.radius N M θ 0
           let v := arcDirection b r l (σ • L)
           h.BackTests t (readingVelocity t (b r).2.1 v) (σ • L) (Real.log t) y N σ)
    (hsw : ∀ n ∈ Ico (g.grid.firstFace (Real.log (Tangent.Radii.radius N M θ 0)))
        (g.grid.firstFace (endTime)), ∀ hn : n < g.grid.k,
        h.RawSwitch hn (0,arcDirection b r l (σ • L),0) σ b₀ C) :
    h.RowBalance q₀ fr.around (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) := by
  let t := Tangent.Radii.radius N M θ 0
  let v := arcDirection b r l (σ • L)
  let X := readingVelocity t (b r).2.1 v
  have hh : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p₁).2.1
    rw [hh] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [hM]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  obtain ⟨D₁,hD,h₁,h₂⟩ := he
  have hv : forward t (b r).2.1 X = (0,v,0) := reading_forward (p₁.pos (Nat.zero_le _)) hg v
  have hsp := jet_speed p₁ hm hs hL hl (hj.trans he') (hM.trans he')
  have hy' : y ≤ endTime := hy.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.beta]) g.pos.le)
  have q₁ : g.Shot (endTime) := g.strip_shot ((by linarith only [g.pos] : -M ≤ -M/100).trans
    (hy₀.trans hy')) le_rfl
  have hfe : Cubic.Feed.fees g.grid.logPoint (h.massSignal t X)
      (g.grid.firstFace (Real.log t)) (g.grid.firstFace (endTime)) ≤ σ/N := by
    refine h₂ h X hi hx fr q₁ le_rfl hg' p₁.positive.le p₁.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hn hₙ
    rw [hv]
    exact hD h hₙ fr.around hg' hs.le hsp (hsw n hn hₙ)
  have hsrc := hcv.source fr.around h₀ hmove p₁ hi hx q₀ hy q₁ hn he₀ hR hN hs.le
    (p₁.pos (Nat.zero_le _)) hc hfe
  refine Room.source_row (h:=h) (hu:=hu) (b₀:=b₀) (C:=C) p₁ ⟨D₁,hD,h₁⟩ hi hx fr q₀ hy' hs hL hm hl hj hM ho hmove hn het hms
    hy₀ ht hj₀ hd hk hsrc ?_
  intro n hn hₙ
  exact hsw n ⟨hn.1,hn.2.trans_le (g.grid.first_le (hy'.trans q₁.arc.2))⟩ hₙ

end Gauge
end Critical.Shield.Method.Vary
