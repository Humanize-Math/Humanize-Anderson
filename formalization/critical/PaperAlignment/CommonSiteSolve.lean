import PaperAlignment.CommonSiteMatrix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteSolveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

theorem site_solve (hx : Trajectory.Body.Safe β J M x)
    (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1) (he : ⌊M⌋₊ = ⌊A⌋₊)
    (ht : g.Shot t) (hj : j < (v.sample x).r.k) (ha : t ∈ (v.sample x).r.arc j) :
    ∃ (y : Contact (Space Ω) β) (i : ℕ), Face (v.sample x) t i ∧ Solution (v.sample x) i t y ∧
      y.a.ω = matrixSymbol (G x) ∧ y.b = g.frozenSample M x t := by
  obtain ⟨y,hc⟩ := rolling_solution g hx hl hu ht.bound ht.arc
  obtain ⟨hi,hi',_⟩ := g.scan_agree (v:=v) hl he hj ha
  have hh := g.rolling_sync v x hl he
  let b := v.sample x
  let a := g.rolling M x
  have hs : Sync a b := hh
  have hx' := (b.r.logPoint_mono (Nat.zero_le _)).trans ha.1
  have hy := ha.2.trans (b.r.log_terminal _)
  have ht' : t ≤ a.r.logPoint a.r.k := ht.arc.2.trans (g.grid.log_terminal _)
  obtain ⟨eq,hp⟩ := b.r.first_match a.r hs.start.symm hx' hy ht'
  refine ⟨y,_,⟨hi.le,hi'⟩,
    ⟨hc.symbol.trans hh.symbol,?_,hc.time,hc.short,hc.unit,hc.potential⟩,?_,hc.phase⟩
  · have hh' : y.b = a.pre (a.r.firstFace t) := hc.phase
    rw [←eq] at hh'
    exact hh'.trans (hs.phase _ (fun l h => (hp l h).symm))
  rw [hc.symbol]
  have h₀ : (g.rollingPoint M x).G = G x :=
    (values (g.pos.trans_le (le_max_left A M)) x (by rw [max_eq_right hl]; exact hx.toInside : Inside (max A M) x)).2.2
  rw [←h₀]
  rfl

end Gauge
end Critical.Shield.Method.Vary
