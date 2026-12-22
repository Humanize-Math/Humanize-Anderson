import Critical.TransitArcShiftedEdge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcShiftCloseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000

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


variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁} {E E' : ℕ → ℝ}

def PrefixShifted (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y : ℝ) (L : Coordinates.Kinetic) (σ : ℝ) (w : GridDrop.Rates β C Z κ) : Prop :=
  ∀ n < v.grid.firstFace y, ∀ hn : n < v.grid.k,
    Meter.Drop.Shifted (v.dropBudget w n hn) (v.grid.tiles n) law₀
      (v.samplesAt n p z c k i) (v.samplesAt (n+1) p z c k i)
      r (v.grid.t (n+1)) (anchor p z k i) L σ
      (GridDrop.envelope β (scale j))

theorem PrefixShifted.close (h : v.PrefixShifted p z c k i r y L (Meter.arcWeight N j p z k/N) d)
    (ha : MovingWindow m φ B (scale j) d) (g : v.Shot y)
    (e : Ends β D₀ j p z) (hw : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/2048)
    (hc : ∃ U : ℝ≥0, LipschitzWith U c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hp : v.Pulses p z c k i r) (hl : ‖L‖ ≤ 1)
    (hn : 1 ≤ N) (hm : N ≤ scale j) (hk : 6 ≤ K) (hδ : δ ≤ 1)
    (hE : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ K/N*N^(-δ)/4)

    (hq : let b := v.physicalTable p z c k i r
          let l := v.grid.firstFace y
          v.prefixPulse y p z c k i r =ᵐ[law₀]
            Meter.changeScreen (b.d l) (b.t l) (τ (-y)) (anchor p z k i) (b.P l))
    (hf : let b := v.physicalTable p z c k i r
          let l := v.grid.firstFace y
          Meter.Contractions law₀ (b.d l) (b.t l) (τ (-y)) (anchor p z k i) L (b.P l)
            (Meter.arcWeight N j p z k/N) (y-b.time l) (E' l))
    (ht : let b := v.physicalTable p z c k i r
          ∀ n < v.grid.firstFace y, Meter.Contractions law₀ (b.d n) (b.t n) (b.t (n+1))
            (anchor p z k i) L (b.P n) (Meter.arcWeight N j p z k/N) (b.duration n) (E' n)) :
    ∃ F G : ℕ → ℝ, Meter.Table.Intervals (v.prefixTable y p z c k i r) law₀
      (anchor p z k i) L (Meter.arcWeight N j p z k) N E' F G ∧
      ∑ n ∈ Finset.range (v.prefixTable y p z c k i r).n, balance E F G n ≤ K/N*N^(-δ)/2 := by
  obtain ⟨C',Z',θ',κ,d',hc',hz,ht',h',hcross,hraw,hdrop⟩ := ha
  have hn' : (v.grid.firstFace y : ℝ) ≤ q.setup.loss.K * scale j :=
    le_trans (by exact_mod_cast g.bound : (v.grid.firstFace y : ℝ) ≤ v.grid.k) v.grid.count
  have hbill := hdrop.total.bill hn' hn hm hk hδ hE
  let b := v.physicalTable p z c k i r
  let l := v.grid.firstFace y
  let a := anchor p z k i
  let σ := Meter.arcWeight N j p z k/N
  let X := Meter.ordinary (b.d l) (τ (-y)) a 0
  let Y := Meter.observed (b.d l) (τ (-y)) a L
    (Meter.changeScreen (b.d l) (b.t l) (τ (-y)) a (b.P l)) σ
  obtain ⟨F,G,he,h₁,h₂,h₃,h₄,hpaid⟩ :=
    finish_balance (u:=variance X law₀) (v:=variance Y law₀) hbill
  refine ⟨F,G,Meter.Table.Intervals.stop ht ?_ hf
    (Meter.Insertion.same hq h₁ h₂ h₃ h₄),hpaid⟩
  intro n hn₀
  rw [(he n hn₀).1,(he n hn₀).2]
  have hnn := hn₀.trans_le g.bound
  have hs' : 1/Real.sqrt (scale j) ≤ β/1024 :=
    hs.trans (by linarith only [q.beta])
  have hu := segment_mem hi (Ioo_subset_Icc_self hr)
  have hsafe := e.safe hw (by linarith only [q.short]) hT (lt_add_one T) (_,_) ⟨hu,
    Ioo_subset_Icc_self (hd _ hu).1⟩
  have hx := (e.matrix_close hu).trans (hw.small.trans hs')
  have hy := v.room_end hsafe.toInside hx
  have hH := mul_le_mul_of_nonneg_right hz v.pos.le
  have hE' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc' v.pos.le)
  have hab : ((GridDrop.envelope β (scale j))⁻¹)^4 ≤ (GridDrop.jump β (scale j))^2 := by
    unfold GridDrop.envelope GridDrop.jump
    rw [← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    linarith
  refine shift_insert (d:=d') hnn e hw hT hs hc (fun t ht => (hd t ht).1) hi hr hp hl
    (Real.exp_pos _) (Real.exp_pos _) hab (hdrop.cost _ _ _)
    (prefix_alarm hdrop.alarm g e hw hT hs' hd hi hr hn₀)
    (hy.desk_variance hnn h' hcross hraw hx ((at_node e hi).trans (hw.small.trans hs')))
    (hy.desk_remote hnn h' hcross hx ((at_node e hi).trans (hw.small.trans hs')) rfl rfl) ?_
  have hmove := h n hn₀ hnn
  exact ⟨hmove.start,hmove.jump.mono (fun _ hrem => hrem.imp_left fun hr => hr.loosen hH hE' ht' hE' le_rfl)⟩

end Gauge
end Critical.Shield.Method.Vary
