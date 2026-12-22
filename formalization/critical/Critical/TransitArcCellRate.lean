import Critical.TransitArcCellLink

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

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
local notation "τ" => RealAxis.HeatSymbol.time

open Critical.Trajectory.FirstContact.Outer.Residual
local notation "Op" => UnitTorusOperator

local notation "H₀" => UnitTorusL2
local notation "P₀" => Seed.product P
variable {D' ε H E : ℝ} {n : ℕ}


variable {f g : H₀} {x' : State} {d : ℝ} {a₁ a₂ : UnitTorus}


def firstRate (q : Plan β) (φ : UnitTorusMollifier) (B J : ℝ) :=
  1+(2+linkCost q B J+128/(β/2))*cellFee (cellNoise φ) J/(β/2)

theorem firstRate_large (q : Plan β) (φ : UnitTorusMollifier) (hb : 0 ≤ B) (hJ : 0 ≤ J) :
    1 ≤ firstRate q φ B J := by
  have hc := linkCost_nn q hb hJ
  have hβ := q.beta
  unfold firstRate cellFee
  exact le_add_of_nonneg_right (by positivity)

theorem first_rate_cost {t w V : ℝ} (q : Plan β) (φ : UnitTorusMollifier)
    (hb : 0 ≤ B) (hJ : 0 ≤ J)
    (ht : 0 < t) (hw : t ≤ w^2) (hn : 0 < N) (hv : V ≤ 128/t) :
    let S := t/(β/2)
    let A := cellFee (cellNoise φ) J/N
    S*A ≤ w^2*(firstRate q φ B J / N) ∧
    S*A+S*linkCost q B J*A+S*A+V*(S^2*A) ≤ w^2*(firstRate q φ B J / N) := by
  intro S A
  have hc := linkCost_nn q hb hJ
  have hβ := q.beta
  have ha : 0 ≤ A := by unfold A cellFee; positivity
  have hs : 0 ≤ S := by unfold S; positivity
  have he : S*A+S*linkCost q B J*A+S*A+128/t*(S^2*A) ≤ w^2*(firstRate q φ B J/N) := by
    refine le_trans (b := t*(firstRate q φ B J/N)) ?_
      (mul_le_mul_of_nonneg_right hw (div_nonneg
        (zero_le_one.trans (firstRate_large q φ hb hJ)) hn.le))
    refine le_trans (b := t*((firstRate q φ B J-1)/N)) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (sub_le_self _ zero_le_one) hn.le) ht.le)
    unfold S A firstRate
    field_simp
    ring
  exact ⟨le_trans (by linarith only [mul_nonneg hs ha,mul_nonneg (mul_nonneg hs hc) ha,
    show 0 ≤ 128/t*(S^2*A) by positivity]) he,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hv (by positivity))).trans he⟩

variable {h : Gauge W φ m B M}

theorem FirstCell.rms (hx : FirstCell M N J x) (h : Gauge W φ m B M)
    (hn : 0 < N) (hi : Real.exp (-M)*(2*(φ.radius+3)) < 1) (hJ : 0 ≤ J)
    (hk : ‖kinetic x‖ ≤ β/1024) (ha : ‖a‖ ≤ β/1024)
    (hf : ‖f‖ ≤ 16*(Real.exp (-M))^2) (hg : ‖g‖ ≤ 16*(Real.exp (-M))^2) :
    RMS P₀ (localEntry (h.firstOp a x) f g)
      ((Real.exp (-M))^2*(firstRate q φ B J/N)) := by
  have hu := hx.test h hn hi
  have hs := (h.gap_gridPhase (Nat.zero_le _) hx.inside hk ha).origin
  exact (hu.pair (Meter.reaction_link hs) hu hf hg).weaken
    (first_rate_cost q φ (h.start 0).hb.le hJ hs.positive h.first_time hn le_rfl).1

theorem FirstCellStep.rms (hh : FirstCellStep M N J (b u) (b r) (σ⁻¹*(u-r)⁻¹))
    (h : Gauge W φ m B M) (hn : 1 ≤ N) (hu : M ≤ 2*N)
    (hi : Real.exp (-M)*(2*(φ.radius+3)) < 1) (hJ : 0 ≤ J)
    (hd : σ⁻¹*(u-r)⁻¹ ≠ 0) (hx : FirstCell M N J (b u)) (hx' : FirstCell M N J (b r))
    (hk : ‖kinetic (b u)‖ ≤ β/1024) (hk' : ‖kinetic (b r)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/1024) (hl : ‖L‖ ≤ 1)
    (hG : ∀ i j, |σ⁻¹*(u-r)⁻¹| * |G (b u) i j-G (b r) i j| ≤ 2)
    (hf : ‖f‖ ≤ 16*(Real.exp (-M))^2) (hg : ‖g‖ ≤ 16*(Real.exp (-M))^2) :
    RMS P₀ (localEntry (h.firstSecant a L b σ r u) f g)
      ((Real.exp (-M))^2*(firstRate q φ B J/N)) := by
  have hp := zero_lt_one.trans_le hn
  have hs := (h.gap_gridPhase (Nat.zero_le _) hx.inside hk ha).origin
  have ht := (h.gap_gridPhase (Nat.zero_le _) hx'.inside hk' ha).origin
  have hv := hh.link (h.room_end hx.inside hk) (h.room_end hx'.inside hk')
    hn hu hd hJ hG hs ht
  have hj := (Meter.jet_link hs.positive hs.small L).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 128) hl) hs.positive.le)
  exact (cell_secant (hx.test h hp hi) (hx'.test h hp hi)
    (hh.test h hx.inside hx'.inside hp hi) (Meter.reaction_link hs) (Meter.reaction_link ht)
    hv (Meter.screenJet (h.grid.t 0) a L) hf hg).weaken
    (first_rate_cost q φ (h.start 0).hb.le hJ hs.positive h.first_time hp hj).2

end Gauge
end Critical.Shield.Method.Vary
