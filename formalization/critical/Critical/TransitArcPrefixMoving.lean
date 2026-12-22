import Critical.TransitArcDropSpatial
import Critical.TransitArcDropOrdinary
import Critical.TransitArcDropMoving
import Critical.TransitArcPrefixPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPrefixMovingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000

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
variable {E F G : ℕ → ℝ}


variable {Z θ₁ : ℝ} {d : GridDrop.Rates β C Z θ₁}


def MovingWindow (m : Method q.setup) (φ : UnitTorusMollifier) (B N : ℝ)
    (_ : GridDrop.Rates β C Z θ₁) : Prop :=
  ∃ C' Z' θ' κ, ∃ d' : GridDrop.Rates β C' Z' θ',
    C ≤ C' ∧ Z ≤ Z' ∧ θ' ≤ θ₁/2 ∧ CrossRange m φ B κ d' ∧
    CrossWindow q B N C' κ ∧ RawWindow q N C' Z' θ' κ ∧ DropWindow q B N d'

theorem moving_windows (m : Method q.setup) (φ : UnitTorusMollifier) (B : ℝ)
    (d : GridDrop.Rates β C Z θ₁) :
    ∀ᶠ N in atTop, MovingWindow m φ B N d := by
  obtain ⟨C',Z',θ',κ,d',hc,hz,ht,h⟩ := cross_range m φ B C Z (θ₁/2) (half_pos d.decay)
  filter_upwards [h.windows,h.raw,drop_windows q B d'] with N h₁ hr h₂
  exact ⟨C',Z',θ',κ,d',hc,hz,ht,h,h₁,hr,h₂⟩

def PrefixMoving (v : Gauge W φ m B (scale j)) (p z : Record.Box) (c : ℝ → ℝ)
    (k i : ℕ) (r y : ℝ) (L : Coordinates.Kinetic) (σ : ℝ) (w : GridDrop.Rates β C Z κ) : Prop :=
  let b := v.physicalTable p z c k i r
  ∀ n < v.grid.firstFace y, ∀ hn : n < v.grid.k,
    Meter.Drop.Moving (v.dropBudget w n hn) (v.grid.tiles n) law₀
      (v.samplesAt n p z c k i) (v.samplesAt (n+1) p z c k i)
      r (v.grid.t n) (v.grid.t (n+1)) (anchor p z k i) L (b.P n) (b.P (n+1)) σ
      (GridDrop.envelope β (scale j))

theorem PrefixMoving.close (h : v.PrefixMoving p z c k i r y L σ d)
    (ha : MovingWindow m φ B (scale j) d) (g : v.Shot y)
    (e : Ends β D₀ j p z) (hw : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1)
    (hn : 1 ≤ N) (hm : N ≤ scale j) (hk : 6 ≤ K) (hδ : δ ≤ 1)
    (hE : ∑ l ∈ Finset.range (v.grid.firstFace y+1), E l ≤ K/N*N^(-δ)/4) :
    ∃ F G : ℕ → ℝ, v.PrefixCharges p z c k i r y L σ F G ∧
      ∑ n ∈ Finset.range (v.prefixTable y p z c k i r).n, balance E F G n ≤ K/N*N^(-δ)/2 := by
  obtain ⟨C',Z',θ',κ,d',hc,hz,ht,h',hcross,hraw,hdrop⟩ := ha
  have hh : v.PrefixLocal p z c k i r y L σ d' := by
    intro n hn' hn
    have hu := segment_mem hi (Ioo_subset_Icc_self hr)
    have hsafe := e.safe hw (by linarith only [q.short]) hT (lt_add_one T) (_,_) ⟨hu,
      Ioo_subset_Icc_self (hd _ hu).1⟩
    have hx := (e.matrix_close hu).trans (hw.small.trans hs)
    have hy := v.room_end hsafe.toInside hx
    have hH := mul_le_mul_of_nonneg_right hz v.pos.le
    have hE := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc v.pos.le)
    exact (h n hn' hn).complete hH hE ht hE le_rfl
      (hy.desk_variance hn h' hcross hraw hx ((at_node e hi).trans (hw.small.trans hs)))
      (hy.desk_remote hn h' hcross hx ((at_node e hi).trans (hw.small.trans hs)) rfl rfl)
  exact hh.close hdrop g e hw hT hs hd hi hr hn hm hk hδ hE

end Gauge
end Critical.Shield.Method.Vary
