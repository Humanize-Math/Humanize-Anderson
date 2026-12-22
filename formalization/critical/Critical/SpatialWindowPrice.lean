import Critical.AnnulusFrozenTickets
import Critical.SpatialWindowPay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
namespace Room
open Shot Shot.Backheat Tangent Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)


theorem flexible_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) {χ : ℝ}
    (hχ : 0 < χ) (a : ℕ) (n : ℕ) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {l k : ℕ}
    {v : Input} {U : (ℕ → Ω) → Op} {σ c H u : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]
    {η b₀ ε D κ K C : ℝ} {o : ℕ} {E : Set (ℕ → Ω)} (h : s.Room w)
    (hl : l < k) (hk : k ≤ s.grid.k),
    μ ≤ ν₀ → 0 < σ → 0 ≤ H → σ*‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H →
    A^(f+2+2*(4*n))*s.grid.t 0 ≤ s.grid.t (l+1) → 0 ≤ ε → 0 ≤ b₀ → c+26 ≤ η →
    FrozenWindow s (f+2+2*(4*n)) n b₀ K η C ε D κ o →
    MeasurableSet E → (∀ᵐ z ∂μ, z ∉ E →
      Cloud.CompactPast s.grid (fun r => h.frozenMask r z) k n (f+2+2*(4*n)) A) →
    h.FrozenCells k χ (256*((u+1)+2)) → s.buffer ≤ χ*Real.sqrt (s.grid.t (l+1)) →
    h.FrozenTickets (hl.trans_le hk) f n (a+Even.offsetDegree χ A) u c H σ μ E v U →
    Guard μ (fun x => h.frozen_touch l x \ E)
      (fun z x => σ*‖h.frozenVectorRate l z v (U z) x‖) ((A^32)⁻¹*H) := by
  let d := f+2+2*(4*n)
  let p := (d+2)*(6*n+7)
  filter_upwards [Gauge.account W φ m B, Board.modest_count (W:=W) (φ:=φ) (B:=B) m,
    Board.loss_eventually d p n, flexible_discount W φ m B hχ a (Board.order d p)]
    with A ha hm hprice hdis s w l k v U σ c H u μ hμ η b₀ ε D κ K C o E h hl hk
      hm' hs hh hv ht he hb hη hp hE hc hcell hbuffer hdata
  have hd : h.FrozenDiscount l (a+Even.offsetDegree χ A) (Board.order d p) u := hdis h hcell hl hk hbuffer
  exact (frozen_choices_bound (ha s) (hm s) hm' hs hh hv (hl.trans_le hk)
    hl.le hf ht he hb hp hE hc hd hdata).mono (hprice hh hη)

end Room
end Gauge
end Critical.Shield.Method.Vary
