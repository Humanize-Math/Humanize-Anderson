import Critical.TransitArcScalarAxisTravel
import Critical.TransitArcTurnRun
import Critical.TransitArcLoopJumpRow
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPathAxisInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {b₀ : ℝ} {hu : β ≤ 1/100000000}

theorem PathProbes.axis
    (p₁ : Fit N M θ)
    (he : BackLaw W φ m B b₀ C M)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (fr : g.FreeLevel (b r)) (q₀ : g.Shot y) (hy : y ≤ -(2*β)*M)
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hm : cellMassSpeed M N J σ b r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (ho : OriginAtBase W φ m B J N hu) (hmove : MovingProbes m)
    (hn : Cubic.Feed.Wide N) (het : Cubic.Feed.Early β M) (hms : MassSwitchLaw W φ m B M)
    (hy₀ : -M/100 ≤ y) (ht : y ≤ 0) (hj₀ : 0 ≤ J)
    (hk : 64*(J+40) ≤ Tangent.Origin.root N)
    (h₀ : OrdinaryLaw W φ m B J R N) (he₀ : Cubic.Feed.Early (β/4) M)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hc : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (Real.exp (β/2*M)*σ))
    (hfl : ReflectedLaw W φ m B N)
    (hlift : EvidenceLift W φ m B J R b₀ C N)
    (hfold : FoldLift W φ m B J R b₀ C N)
    (hang : AngleLaw W φ m B J R N) (hlog : 100 ≤ Real.log N)
    (ha : TurnPrices W φ m B J R b₀ C N) (hlaw : TurnLaw W φ m B b₀ C M) (hf : 0 < b₀)
    (hg' : ‖(b r).2.1‖ ≤ 1)
    (hsp : ‖((0:ℝ),arcDirection b r l (σ • L),(0:State))‖ ≤ Real.exp (7*M)*σ)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ b₀ C) :
    let t := Tangent.Radii.radius N M θ 0
    let V := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace (Real.log t)) (g.grid.firstFace y)
      (Real.log t) y (fun n z =>
        ‖fr.around.self_of_nhds.kineticTrace t V n z - σ • L‖ ≤
          106*σ/Tangent.Origin.root N^2) := by
  let h := fr.around.self_of_nhds
  have hsw := d.2
  let t := Tangent.Radii.radius N M θ 0
  let v := arcDirection b r l (σ • L)
  let X := readingVelocity t (b r).2.1 v
  have hh : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh
  obtain ⟨D₁,hD,h₁,h₂⟩ := he
  have hv : forward t (b r).2.1 X = (0,v,0) := reading_forward (p₁.pos (Nat.zero_le _)) hg v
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
  let p := g.scheduled p₁ hu (Nat.zero_le _)
  have hr : -3*N ≤ Real.log t := (Real.le_log_iff_exp_le (p₁.pos (Nat.zero_le _))).mpr p₁.origin.1
  have hjm : Cubic.jumps g.grid.logPoint (h.kineticTrace t X)
      (g.grid.firstFace (Real.log t)) (g.grid.firstFace y) ≤ driftScale N σ := by
    refine h₁ h X hi hx fr q₀ hy' hg' p₁.positive.le p₁.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hn hₙ
    rw [hv]
    exact hD h hₙ fr.around hg' hs.le hsp (hsw n
      ⟨hn.1,hn.2.trans_le (g.grid.first_le (hy'.trans q₁.arc.2))⟩ hₙ)
  have hJ : ‖σ • L‖ ≤ σ := by
    rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le hL
  have hstart : ‖p.kineticRow h fr.around t X - σ • L‖ ≤ σ/Tangent.Origin.root N^2 := by
    refine ((ho hi hx fr p₁).estimate (v:=arcDirection b r l (σ • L)) (t:=t) p₁.positive.le
      hj₀ hs.le (origin_mass p₁ hm hs) (origin_slope hl hs) hJ).trans ?_
    have hp : 1 ≤ Tangent.Origin.root N := by linarith only [hn.2.1]
    have hn' := zero_lt_one.trans_le hp
    have hu : J+40 ≤ Tangent.Origin.root N^2 :=
      (by linarith only [hk,hj₀] : J+40 ≤ Tangent.Origin.root N).trans
        (le_self_pow₀ hp (by decide))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hs.le)
      (by positivity : 0 ≤ Tangent.Origin.root N^4)).trans_eq ?_
    field_simp
    ring
  have hcv := d.jumps fr.around p₁ hlog hu hi hx hlift hs hy q₀ hn ha hlaw fr hf hg' hsp het q₁
  have ht₀ := p₁.pos (Nat.zero_le _)
  have h₃ := hcv.third fr.around p₁ hlog hu hi hx hlift hs hy q₀ hn hfold hmove het hy₀ q₁
  have h₂' := h₃.layers fr.around p₁ hlog hu hi hx hlift hs hy q₀ hn hang q₁
  have h₁' := h₂'.tests fr.around p₁ hlog hu hi hx hlift hs hmove hy q₀ hn he₀ het hR hN hc h₀ q₁ hfe
  have htests := h₁'.tests fr.around p₁ hlog hu hi hx (by
    intro M' θ' g' x' u' σ' fit int safe w hw hσ a X' j' hj' y' ht' hl' hr' hz'
    obtain ⟨Y,hY,hv',_,hp',_⟩ := hlift fit int safe w hw hσ a X' hj' ht' hl' hr' hz'
    exact Cubic.Warm.zero_test hY hv' (hp'.trans (mul_le_mul_of_nonneg_left
      (hn.duo hσ) (Alarm.Mass.pos y').le))) hs hmove hfl hy q₀
  exact htests.uniform fr.around h₀ hmove p₁ hi hx hy q₁ hn he₀ hR hN hs.le ht₀ hc
    hJ hfl het hfe p q₀ hr ((first_early p₁).trans hy₀) ht hms hjm hstart

end Room
end Gauge
end Critical.Shield.Method.Vary
