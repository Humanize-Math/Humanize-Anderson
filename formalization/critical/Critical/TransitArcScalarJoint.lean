import Critical.TransitArcTurnRow
import Critical.TransitArcScalarTrial

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {H : ℝ} {w : Fast}

def Room.ArcTrial (h : g.Room (-M,x,0)) (v : State) (L : Coordinates.Kinetic) (w : Fast)
    (y N σ δ H b₀ C : ℝ) : Prop :=
  ∃ θ, Fit N M θ ∧ h.PathProbes v (Tangent.Radii.radius N M θ 0) N σ b₀ C ∧
    h.Trial v L w (Tangent.Radii.radius N M θ 0) y N σ δ H

theorem Room.ArcTrial.joint {h : g.Room (-M,b r,0)}
    (d : h.ArcTrial (arcDirection b r l (σ • L)) L w y N σ δ H b₀ C)
    (he : BackLaw W φ m B b₀ C M)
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
    (hfl : ReflectedLaw W φ m B N) (hd₀ : 0 ≤ δ)
    (hlift : EvidenceLift W φ m B J R b₀ C N)
    (hfold : FoldLift W φ m B J R b₀ C N)
    (hang : AngleLaw W φ m B J R N) (hlog : 100 ≤ Real.log N)
    (htp : TurnPrices W φ m B J R b₀ C N) (htl : TurnLaw W φ m B b₀ C M)
    (hb₀ : 0 < b₀)
    (hH : 2*H^5 ≤ Tangent.Origin.root N^2) (hH' : H ≤ Tangent.Origin.root N^75)
    (h₁ : |w.1| ≤ N*σ) (h₂ : w.2 = (N*σ) • L) :
    let V := h.terminalChannels q₀ (arcDirection b r l (σ • L))
    h.CubicBalance q₀ (arcDirection b r l (σ • L)) L σ (N^(-(2*δ))) ∧
    ∃ b₁ v₁ : ℝ, Meter.Flight N (N*σ) H δ (kinetic (b r)) L w
      (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ) b₁ v₁ := by
  intro V
  obtain ⟨θ,p₁,hcv,htrial⟩ := d
  let v := arcDirection b r l (σ • L)
  have hh : h.data.g = (b r).2.1 := (values h.pos (b r) h.inside).2.1
  have hg : 0 < (b r).2.1 := h.data.g_positive.trans_eq hh
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    have hu := (h.plate_strength (plate_at_base hx) p₁).2.1
    rw [hh] at hu
    have hu' := hu.trans ((div_le_one g.pos).mpr (by linarith only [hM]))
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hu',sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed p₁ hm hs hL hl (hj.trans he') (hM.trans he')
  have hy' : y ≤ endTime := hy.trans (mul_le_mul_of_nonneg_right
    (by linarith only [q.beta]) g.pos.le)
  have q₁ : g.Shot (endTime) := g.strip_shot ((by linarith only [g.pos] : -M ≤ -M/100).trans
    (hy₀.trans hy')) le_rfl
  have hd₁ : h.ArcProbes v N σ b₀ C := ⟨θ,p₁,hcv⟩
  have hrw := hd₁.row (hu:=hu) he hi hx fr q₀ hy hs hL hm hl hj hM ho hmove hn het hms
    hy₀ ht hj₀ hd hk h₀ he₀ hR hN hc hfl hd₀ hlift hfold hang hlog htp htl hb₀
  exact ⟨hrw.cubic q₀ h fr.around,hcv.flight fr.around p₁ hlog hu hi hx hs hy q₀ hn htp htl fr
    hb₀ hg' hsp het q₁ hlift hmove hy₀ hd hH hH' hd₀ h₁ h₂ htrial⟩

end Gauge
end Critical.Shield.Method.Vary
