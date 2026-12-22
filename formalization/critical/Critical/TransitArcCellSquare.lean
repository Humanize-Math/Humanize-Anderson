import Critical.TransitArcCellDeck

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance firstCellSquareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "Z₀" => Tape 0

def patchWidth (φ : UnitTorusMollifier) := max 8 (max φ.radius 2)

theorem first_square_patch (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) :
    ∃ E κ : ℝ, 0 ≤ E ∧ 0 < κ ∧ ∀ᶠ M in atTop, ∀ {g : Gauge W φ m B M}
      {x : State} {a : Coordinates.Kinetic}, Inside M x →
        ‖kinetic x‖ ≤ β/1024 → ‖a‖ ≤ β/1024 →
        FirstPatch P₀ (g.firstOp a x) M E (patchWidth φ) κ := by
  have hd := half_pos q.beta
  obtain ⟨C,κ,hC,hκ,h⟩ := Meter.rapid_mixed (Ω:=Z₀) hd
  let B₀ := B+3
  let E := 256*B₀^2*linkFee B₀ C (β/2)
  have he : 0 ≤ E := by unfold E linkFee B₀; positivity
  have hp : Tendsto (fun u : ℝ => 2*Real.pi*Real.exp (-u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2*Real.pi)
  refine ⟨E,κ,he,hκ,?_⟩
  filter_upwards [hp.eventually (ge_mem_nhds zero_lt_one)] with M hπ g x a hx hk ha
  let r := g.room_end hx hk
  let w := Real.exp (-M)
  have hw : 0 < w := Real.exp_pos _
  have hu : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr g.pos.le)
  have hs := r.first_secure hk ha
  have hr (z : Z₀) : Rapid (Meter.reaction (r.play 0 0) (g.grid.t 0) a z) w C κ := by
    exact fun {_ _} hf => h hw hu hπ g.first_time r.cube z
      r.firstDeck_principal (r.first_ready z) hs hf
  have hl := patch_link r.first_patch hw hd hC g.first_time hs hr
  exact ⟨r.firstDeck,he,r.firstDeck_split (le_max_right _ _),
    hl.local_entry r.first_patch r.first_patch hw (le_max_left _ _) r.firstDeck_meas
      (r.firstDeck_entry a)⟩

theorem first_square_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (T : ℝ) :
    ∀ᶠ N in atTop, ∀ {M : ℝ} {g : Gauge W φ m B M} {x : State} {a : Coordinates.Kinetic},
      N ≤ M → M ≤ 2*N → Inside M x → x.1 ∈ Ioo (low M T) (high M T) →
      ‖kinetic x‖ ≤ β/1024 → ‖a‖ ≤ β/1024 →
        firstSpread law₀ (g.firstSquare a x) (N^(1/100:ℝ)) N := by
  obtain ⟨E,κ,_,hκ,h⟩ := first_square_patch W φ m hB
  have hi : Tendsto (fun u : ℝ => Real.exp (-u)*(2*(φ.radius+3))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (2*(φ.radius+3)))
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (h.and (hi.eventually (gt_mem_nhds zero_lt_one)))
  have hd : 0 < patchWidth φ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) (le_max_left _ _)
  have hJ : (0:ℝ) ≤ max 800 T := le_trans (by norm_num : (0:ℝ) ≤ 800) (le_max_left _ _)
  filter_upwards [first_local_spread P₀ hd hκ (firstRate_large q φ hB.le hJ) E 0,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop m₀] with N h₀ hn hm M g x a hl hu hx hc hk ha
  obtain ⟨hh,hφ⟩ := hm₀ M (hm.trans hl)
  have hcell := first_cell hn hl hu hx hc (le_max_right _ _) (le_max_left _ _)
  exact h₀ ((hh (g:=g) hx hk ha).localize g.pos (hcell.rms g (zero_lt_one.trans_le hn)
    hφ hJ hk ha)) (.of_forall (g.first_entry a x))

end Gauge
end Critical.Shield.Method.Vary
