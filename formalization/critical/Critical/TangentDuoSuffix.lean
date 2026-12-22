import Critical.TangentDuoDrift
import Critical.SpatialRestartSlabFirst

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSuffixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000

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

namespace FlatBoard

open Cubic.Feed (endPrice)
open Cubic.Feed.Scalar (markPrice)
local notation "r₀" => Tangent.Radii.radius N M θ 0
local notation "s₀" => Tangent.Radii.radius M M θ 0
local notation "endTime" => -β*M
local notation "pTime" => -(2*β)*M
variable {H f d₀ : ℝ} {e : State}

theorem final_covariance (p : Tangent.Budget) {H v : ℝ} (hN : 1 ≤ N) (hs : 0 < σ)
    (hC : 1 ≤ p.C) (hK : 100*p.C*H ≤ N^(1/50:ℝ))
    (hR : p.R ≤ Real.sqrt N) (hg : 1 ≤ p.g*Real.sqrt N)
    (h : |v/σ| ≤ H/N) :
    p.R*(|v|/p.g) ≤ p.slack (N^(1/50:ℝ)*σ) := by
  have hn := zero_lt_one.trans_le hN
  have hc := zero_lt_one.trans_le hC
  have hp := p.coupling
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs] at h
  have hd : p.R/p.g ≤ N := by
    rw [div_le_iff₀ hp]
    refine hR.trans ?_
    have ht := mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg N)
    rw [one_mul,mul_assoc,Real.mul_self_sqrt hn.le,mul_comm p.g] at ht
    exact ht
  calc
    _ = (p.R/p.g)*|v| := by ring
    _ ≤ N*(H/N*σ) := mul_le_mul hd h (abs_nonneg _) hn.le
    _ = H*σ := by field_simp
    _ ≤ _ := by
      rw [Budget.slack,le_div_iff₀ (by positivity : 0 < 100*p.C)]
      linarith only [mul_le_mul_of_nonneg_right hK hs.le]

theorem end_price_large {U : ℝ} (hK : 0 ≤ K) (hU : 0 ≤ U) : U ≤ endPrice K U := by
  refine le_trans (b := 4*(U+6*K+4)) (by linarith only [hK,hU]) ?_
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {h : g.Room (-M,x,0)} {U : ℝ}

theorem full_rows (b : FlatBoard h θ D₀) (p : Fit N M θ)
    (hu : β ≤ 1/100000000) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hd : h.PathProbes e (r₀) N σ f d₀)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ) (hn : 100 ≤ Real.log N)
    (hn₀ : Cubic.Feed.Wide N) (ha : Room.TurnPrices W φ m B J R f d₀ N)
    (hl : Room.TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (hm : MovingProbes m)
    (hlaw : Room.BackLaw W φ m B f d₀ M)
    (he : h.EndRates e (r₀) N σ K)
    (hky : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ (pTime) →
      ‖q₀.kineticRow h b.room (r₀) (readingVelocity (r₀) x.2.1 e)‖ ≤ 2*σ)
    (hvy : ∀ {y : ℝ} (q₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ (pTime) →
      |q₀.varianceRow h b.room (r₀) (readingVelocity (r₀) x.2.1 e)/σ| ≤ U/N) :
    let Y := readingVelocity (s₀) x.2.1 e
    (∀ i ≤ b.grid.part.count, ‖b.terminalRows.z i Y‖ ≤ endPrice K 2*σ) ∧
    (∀ i < b.grid.part.count, |b.terminalRows.b i Y/σ| ≤ endPrice K U/N) := by
  intro Y
  let X := readingVelocity (r₀) x.2.1 e
  have hn' := zero_lt_one.trans p.positive
  have hm₀ : Real.log (r₀) ≤ (pTime) :=
    (first_early p).trans (by linarith only [mul_le_mul_of_nonneg_right hu g.pos.le,g.pos])
  have hm₁ : -M ≤ (pTime) := (Room.duo_start p hn).trans hm₀
  have hm₂ : (pTime) ≤ (endTime) :=
    mul_le_mul_of_nonneg_right (by linarith only [q.beta]) g.pos.le
  let q₀ := g.strip_shot hm₁ hm₂
  let q₁ := g.strip_shot (hm₁.trans hm₂) le_rfl
  have hk₀ := hky q₀ hm₀ le_rfl
  have hv₀ := hvy q₀ hm₀ le_rfl
  have h₁ : Cubic.jumps g.grid.logPoint (h.kineticTrace (r₀) X)
      (g.grid.firstFace (Real.log (r₀))) (g.grid.firstFace (endTime)) ≤ σ := by
    obtain ⟨_,hD,h₁,_⟩ := hlaw
    have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
    have hv : forward (r₀) x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
    refine le_trans (b:=Tangent.Origin.driftScale N σ) ?_ ?_
    · refine h₁ h X hi hx fr q₁ le_rfl hg' p.positive.le p.low hs.le ?_ ?_
      · rw [hv]
        exact hsp
      intro n hn' hₙ
      rw [hv]
      exact hD h hₙ fr.around hg' hs.le hsp (hd.2 n hn' hₙ)
    exact div_le_self hs.le (one_le_pow₀ (show 1 ≤ Tangent.Origin.root N by
      linarith only [hn₀.2.1]))
  constructor
  · intro i _
    let z := g.flat_shot b.grid i
    change ‖z.kineticRow h b.room (s₀) Y‖ ≤ _
    unfold Y
    rw [← h.terminal_row z b.room (b.grid.fit.pos (Nat.zero_le _)),
      h.terminal_row z b.room (p.pos (Nat.zero_le _))]
    rcases le_total (b.grid.atTime i) (pTime) with hy|hy
    · exact (hky z ((b.grid.first_after p).trans (b.grid.ordered (Nat.zero_le i))) hy).trans
        (mul_le_mul_of_nonneg_right (end_price_large hK zero_le_two) hs.le)
    exact he.kinetic b.room p hm hK hs.le hu q₀ q₁ z hy (b.grid.interval i).2 hk₀ h₁
  intro i hi'
  let z := g.flat_shot b.grid i
  change |z.varianceRow h b.room (s₀) Y/σ| ≤ _
  unfold Y
  rw [h.variance_scale b.room z e (b.grid.fit.pos (Nat.zero_le _)) (p.pos (Nat.zero_le _))]
  rcases le_total (b.grid.atTime i) (pTime) with hy|hy
  · exact (hvy z ((b.grid.first_after p).trans (b.grid.ordered (Nat.zero_le i))) hy).trans
      (div_le_div_of_nonneg_right (end_price_large hK hU) hn'.le)
  have ht : b.grid.atTime i < (endTime) := by
    refine lt_of_lt_of_le ?_ (b.grid.interval (i+1)).2
    rw [FlatGrid.atTime, FlatGrid.atTime,min_eq_left hi'.le,
      min_eq_left (show i+1 ≤ b.grid.part.count from hi')]
    have hs' := (b.grid.part.widths i hi').1
    linarith only [hs',mul_pos b.grid.fit.power (Real.log_pos b.grid.fit.positive)]
  obtain ⟨hc,hch⟩ := hd.changes_before b.room p hn hu hi hx hs ht.le z hn₀ ha hl fr hf hg'
    hsp he₁ q₁
  exact he.covariance b.room p hm hK hU hu q₀ q₁ z hy ht hv₀
    (Cubic.Feed.mark_sum hn₀.1 hc hch)

/-- The terminal point estimate uses the charge at the last grid time for
the kinetic term, and at the preceding grid times for the covariance term. -/
theorem final_axis (b : FlatBoard h θ D₀) {p : Tangent.Budget} (hj : p.J = b.grid.part.count)
    (hp : 1 ≤ p.C) (hn : 1 ≤ N) (hs : 0 < σ)
    (hR : p.R ≤ Real.sqrt N) (hg : 1 ≤ p.g*Real.sqrt N)
    (h₁ : 100*p.C*endPrice K 2 ≤ N^(1/50:ℝ))
    (h₂ : 100*p.C*endPrice K U ≤ N^(1/50:ℝ))
    (h₃ : 100*p.C*C ≤ N^(1/50:ℝ)) (he : g.TerminalControl x e (C*σ)) :
    let Y := readingVelocity (s₀) x.2.1 e
    let S := N^(1/50:ℝ)*σ
    ((∀ i ≤ b.grid.part.count, ‖b.terminalRows.z i Y‖ ≤ endPrice K 2*σ) ∧
     (∀ i < b.grid.part.count, |b.terminalRows.b i Y/σ| ≤ endPrice K U/N)) →
    b.terminalRows.D 0 Y ≤ S/2 →
    b.terminalRows.F 0 Y ≤ 2*p.slack S →
    (∀ i < p.J, b.terminalRows.StationaryStep p Y S i) →
    b.terminalRows.Axis p Y S := by
  intro Y S hpast hand hf hstep
  refine ⟨hp,hand,hf,b.target_paid hj hp (zero_le_one.trans hn) hs.le h₃ he,hstep,
    fun i _ => b.terminal_F_nonneg i Y,?_,?_⟩
  · intro i hi
    have hh := axis_slack p hp (zero_le_one.trans hn) h₁ hs.le
    have hx := (hpast.1 _ ((Nat.succ_le_of_lt hi).trans_eq hj)).trans hh
    exact hx.trans (by linarith only [hx,norm_nonneg (b.terminalRows.z (i+1) Y)])
  intro i hi
  exact final_covariance p hn hs hp h₂ hR hg (hpast.2 i (hi.trans_eq hj))

end FlatBoard

end Gauge
end Critical.Shield.Method.Vary

