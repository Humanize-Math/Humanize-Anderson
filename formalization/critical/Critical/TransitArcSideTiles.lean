import Critical.TransitArcSideTile

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSideTilesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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


open Meter.Trace.Growth



open scoped ContinuousMap


open Meter.Drop
variable {E X : ℝ} {g : Gauge W φ m B M}
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}

theorem ReplayWindow.side_tiles (h : g.ReplayWindow J d) {n : ℕ} (hn : n < g.grid.k)
    (hrare : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, (law₀).real (g.labels (b t) n i) ≤ Real.exp (-β*M))
    (hf : g.Line b r l) (hr : r ∈ Ioo (0:ℝ) 1) (hN : 1 ≤ N) (hj : 800 < J)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hσ : 0 < σ) (hL : ‖L‖ ≤ 1)
    (hd : HasDerivAt (fun u => kinetic (b u)) (σ • L) r)
    (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hm : cellMassSpeed M N J σ b r) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), Nonempty (g.SideTile n hn d (fun u => g.gridPhase n (b u)) (fun u => g.gridPhase (n+1) (b u))
      r a L σ u) := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs r he
  have h₀ := g.room_end (hf.domain _ he) hx
  have hX : 0 < h.X := lt_of_lt_of_le (by norm_num) h.large
  have hh : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have he' : ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ 1/h.X^3 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin,he',(shiftBy_tendsto r σ).eventually hh,
    hf.replay_dist hN hj h.total rfl hσ hL hd hl hm] with u hu hu' hmem hv
  have hu₀ : 0 < u := hu
  have hx' := hs _ hmem
  have h₁ := g.room_end (hf.domain _ hmem) hx'
  have h₂ := h₀.begin_step (n:=n) h₁ h.account h.formula h.large h.gate hu₀ hu' hv.1
  have hπ := h.scale.pi _ (g.grid.last _ hn)
  have f₀ := h₀.desk_pair h₁ hn (Or.inl rfl) hx hx' ha hL h.step h.gap h.potential hπ h₂ hv.2
  have f₁ := h₀.desk_pair h₁ hn (Or.inr rfl) hx hx' ha hL h.step h.gap h.potential hπ h₂ hv.2
  refine ⟨⟨h₀.data.i,?_,?_,fun i => g.labels (b r) n i ∪ g.labels (b (shiftBy r σ u)) n i,
    fun i => (g.labels_measurable _ _ _).union (g.labels_measurable _ _ _),?_,?_⟩⟩
  · exact (h₀.side_lift h₁ h hn (Or.inl rfl) f₀ rfl rfl).some
  · exact (h₀.side_lift h₁ h hn (Or.inr rfl) f₁ rfl rfl).some
  · intro i
    exact (measureReal_union_le _ _).trans ((add_le_add (hrare _ he i)
      (hrare _ hmem i)).trans_eq (two_mul _).symm)
  intro i z hz
  rw [h₀.side_code h₁ (n:=n) (l:=n+1) (f:=fun u => g.gridPhase (n+1) (b u)) (r:=r) (σ:=σ) (u:=u) (Or.inr rfl) rfl rfl,
    h₀.side_code h₁ (n:=n) (l:=n) (f:=fun u => g.gridPhase n (b u)) (r:=r) (σ:=σ) (u:=u) (Or.inl rfl) rfl rfl]
  exact h₀.side_quiet h₁ h hn f₀ f₁ i z hz

end Gauge
end Critical.Shield.Method.Vary
