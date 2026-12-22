import Critical.TransitSparseDense

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseTrimInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open Room Spatial

def Settled (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R A : ℝ) :=
  ∀ {s : Gauge W φ m B A} {w : Input} {x y : ℝ} (p : s.Shot y) (r : s.Shot x)
    (h : s.Room w) (v : Input) (V : ℕ → (ℕ → Ω) → UnitTorusOperator),
    w ∈ Plate β J A → -A/100 ≤ y → y ≤ -β*A → -A/88 ≤ x →
    s.BeforeShot w y (2*R) → (∀ᶠ u in 𝓝 w, s.Room u) →
    MarkedChecks p r h v V → CellsBound p r h v V

theorem trim (hJ : 0 < J) {R : ℝ} (hR : 0 < R)
    (hp : Padded W φ m B J (2*(2*R))) :
    ∀ᶠ A in atTop, Settled W φ m B J R A := by
  obtain ⟨c,hc,hs⟩ := padded_full hJ (by positivity : 0 < 2*R) hp
  filter_upwards [hs,canPay q.beta hc,late_cells W φ m B] with A he ha hl
  intro s w x y p r h v V hw hy hy' hx h₁ h₂ hm
  have hd := he p h hw hy h₁ h₂
  apply hl p r h v V
  intro l hs
  obtain ⟨hl₁,hl₂⟩ := Finset.mem_Ico.mp hs
  obtain ⟨h₁,h₂⟩ := hm l hs
  refine ⟨h₁,?_⟩
  intro i
  obtain ⟨f,hf⟩ := forward_full p h (hy'.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) s.pos.le)) hd ha l hl₂
    (pulse_lower r hx hl₁ (hl₂.trans_le p.bound)) i
  obtain ⟨g,k,hg⟩ := h₂ i
  exact ⟨f,g,k,hg.mono fun z hz hu => ⟨hf z,hz hu⟩⟩

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
