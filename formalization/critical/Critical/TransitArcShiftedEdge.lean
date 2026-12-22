import Critical.TransitArcShiftedInsertion
import Critical.TransitArcPrefixMoving

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 450000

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

open Meter.Trace.Growth


open Meter.Drop
variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁} {n : ℕ}

theorem shift_insert (hn : n < v.grid.k)
    (e : Ends β M₀ j p z) (hw : Window M₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/2048)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T))
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hp : v.Pulses p z c k i r)
    (hl : ‖L‖ ≤ 1) (hA : 0 < A) (hB : 0 < J) (hab : (A⁻¹)^4 ≤ J^2)
    (hcost : (v.dropBudget d n hn).cost ≤ J^2)
    (hal : ∀ᶠ u in 𝓝 r, ∀ l, (law₀).real (v.labels (physicalLine j p z c k i u) n l) ≤
      Real.exp (-β*scale j))
    (hbase : variance (Meter.ordinary (v.samplesAt n p z c k i r)
      (v.grid.t (n+1)) (anchor p z k i) 0) law₀ ≤ A^2)
    (hrem : Remote (v.dropBudget d n hn) (v.grid.tiles n) law₀
      (tile (v.grid.tiles n) (v.samplesAt n p z c k i) (v.samplesAt (n+1) p z c k i)
        r (v.grid.t (n+1)) (anchor p z k i)))
    (hmove : Shifted (v.dropBudget d n hn) (v.grid.tiles n) law₀
      (v.samplesAt n p z c k i) (v.samplesAt (n+1) p z c k i)
      r (v.grid.t (n+1)) (anchor p z k i) L σ A) :
    let b := v.physicalTable p z c k i r
    Meter.Insertion law₀ (b.d n) (b.d (n+1)) (b.t (n+1)) (anchor p z k i) L
      (Meter.changeScreen (b.d n) (b.t n) (b.t (n+1)) (anchor p z k i) (b.P n))
      (b.P (n+1)) σ A J := by
  let a := anchor p z k i
  have hb : β ≤ 1 := by linarith only [q.short]
  have hβ := q.beta
  have h₀ : β/2048 ≤ β/1024 := by linarith only [hβ]
  have ha : ‖a‖ ≤ β/2048 := (at_node e hi).trans (hw.small.trans hs)
  have he (u) (hu : u ∈ Icc (0:ℝ) 1) :
      Inside (scale j) (physicalLine j p z c k i u) ∧
        ‖kinetic (physicalLine j p z c k i u)‖ ≤ β/1024 :=
    ⟨(e.safe hw hb hT (lt_add_one T) (_,_) ⟨segment_mem hi hu,
      Ioo_subset_Icc_self (hd _ (segment_mem hi hu))⟩).toInside,
      (e.matrix_close (segment_mem hi hu)).trans (hw.small.trans (hs.trans h₀))⟩
  have hv := v.table_valid e hw hT (hs.trans h₀) hc hd hi hr
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  refine hmove.insert (J:=v.grid.t n/(β/2)) (M:=v.grid.t (n+1)/(β/2))
    (H:=v.grid.t (n+1)/(β/2)) (live:=fun u => v.labels (physicalLine j p z c k i u) n)
    (ha.trans (by linarith only [hb])) hl ?_ ?_ (hv.marked n hn.le) (hv.marked _ hn)
    (hp n hn.le) (hp _ hn) hA hB hab rfl hcost hbase hrem (fun _ => v.labels_measurable _ _) ?_ ?_
  · filter_upwards [hu] with u hu'
    obtain ⟨h₁,h₂⟩ := he u hu'
    have h := v.room_end h₁ h₂
    exact ⟨(v.gap_gridPhase hn.le h₁ h₂ (ha.trans h₀)).origin,
      (v.gap_at_right hn h₁ h₂ (ha.trans h₀)).origin,
      (v.gap_gridPhase hn h₁ h₂ (ha.trans h₀)).origin,
      (h.principal_gridPhase _).trans (h.principal_gridPhase _).symm⟩
  · filter_upwards [(shiftBy_tendsto r σ).eventually hu,
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (show 0 < β/2048 by positivity)),
      self_mem_nhdsWithin] with h hh h' h''
    obtain ⟨h₁,h₂⟩ := he _ hh
    have ha' : ‖a+h • L‖ ≤ β/1024 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg (le_of_lt (show 0 < h from h''))]
      exact (add_le_add ha (mul_le_of_le_one_right (le_of_lt (show 0 < h from h'')) hl)).trans
        (by linarith only [h'])
    exact ⟨(v.gap_at_right hn h₁ h₂ ha').origin,(v.gap_gridPhase hn h₁ h₂ ha').origin⟩
  · change ∀ᶠ u in 𝓝 r, ∀ l, (law₀).real (v.labels (physicalLine j p z c k i u) n l) ≤
      2*Real.exp (-β*scale j)/2
    rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  filter_upwards [hu] with u hu' l y hy
  exact (v.room_end (he u hu').1 (he u hu').2).site_clear n y l hy

end Gauge
end Critical.Shield.Method.Vary
