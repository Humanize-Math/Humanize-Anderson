import Critical.TransitBorderWrap
import Critical.TransitBorderPay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderCloseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


theorem cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ B in atTop, ∀ {β : ℝ} {q : Plan β} (m : Method q.setup), m.ReadyBasis φ (2+1) B →
    ∀ᶠ A in atTop, ∀ {M : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M)
      (x : Trajectory.Body) (u : Mesh q.setup M g.startTime),
      M = (⌊A⌋₊:ℝ)+1 → ∀ {J : ℝ}, Trajectory.Body.Safe β J M x → Cells g v x u := by
  obtain ⟨B₀,h₀,T,hT⟩ := half_threshold W φ
  filter_upwards [eventually_ge_atTop B₀] with B hB β q m basis
  have hb := h₀.trans_le hB
  have hl : (0:ℝ) ≤ 2+1 := by norm_num
  have he := ((facts φ m hl hb basis.power).and (pay W φ m hl hb basis)).and
    (micro_cost hl hb q.setup.bound)
  obtain ⟨S,hS⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop S,
    eventually_ge_atTop (256*q.setup.loss.K*q.setup.M)] with A ht hs hw M g v x u hM J hx
  let p := record v.pos x
  let ι := (record g.pos 0).i
  have hu : A ≤ M := (Nat.lt_floor_add_one A).le.trans_eq hM.symm
  have he' : ⌊ι.length⌋₊ = ⌊A⌋₊ := congrArg Nat.floor (record_length g.pos 0)
  have he'' : M = (⌊ι.length⌋₊:ℝ)+1 := by rwa [he']
  obtain ⟨⟨hf,hp⟩,hc⟩ := hS _ (hs.trans hu)
  have hc' : Record.Corridor p.i.length p.i := p.size.length.symm ▸ p.size
  have h₀ := g.border v x hu hM.le
  have h₁ := hf p.i ι p.size.length he'' hc'
  rw [he'] at h₁
  have h₂ := h₁ (v.border_width (L := A) (hw.trans hu) hM.le) h₀.good
  have h₃ := hp p.i ι he'' (hT B hB M (ht.trans hu) p.i p.size.length.ge p.size.strength)
    h₀.bottom (h₀.potential (hc _ (v.start x).high))
  rw [he'] at h₃
  unfold Cells
  intro _ _ _ j hj
  exact h₃ g.rolling_good.2.1.1 u j hj h₂ p.c
    (matrixCube_of_upper p.symm p.cube)
    (point_mass p.size.length p.mass) (Trajectory.Body.principal v.pos x hx v.large)

end Border
end Critical.Shield.Method.Vary
