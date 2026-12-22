import Critical.OriginReadPlate
import PaperAlignment.ShapeReadControl

/-! Uniform centered error in the initial window. The hypotheses
on the nonlocal part need only a polynomial prefactor in the
logarithmic scale. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance segoriginReadCenterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance segoriginReadCenterTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {φ W i y} {V J : ℝ}

theorem common_centered_initial (hd : 0 < D) (hk : 0 < κ) (C : ℝ) (n : ℕ)
    (hv : 0 ≤ V) (hj : 0 ≤ J) (hδ : 0 < δ) :
    ∀ᶠ S in atTop, ∀ {φ : UnitTorusMollifier} {i : Cutoff} {y : Contact Ω δ} {γ c w M E : ℝ}
      {j : ℕ} {T : Ω → Tape j},
      1 ≤ S*γ^2 → 0 < γ^2 → γ^2 ≤ 64/S → 1 ≤ y.S^2/i.ε^4 →
      y.S^2/i.ε^4 ≤ S^(1/8:ℝ) → 1 ≤ M → S ≤ 2*M →
      0 < w → w ≤ 1 → y.S=w^2 → 0 ≤ E → E ≤ C*S^n →
      Controlled φ W i y γ c (amplitudeSq i y.S γ) V J →
      SeparateTape P T (D*w) → Local P T (value φ W i y γ c) w E D κ →
      (∫ z, ‖centeredRead P (probeValue (remainder φ W i y γ c) 0) z‖^2 ∂μ) ≤
        (M^(1/100:ℝ)*(amplitudeSq i y.S γ)^2/16)^2 := by
  have hb := coefficient_one hv hj hδ
  filter_upwards [read_distant C D n hk,read_row_final (coefficient V J δ) κ] with S hf hn
  intro φ i y γ c w M E j T hs _ _ ha _ hm hm' hw hw' ht he he' h hs' hl
  obtain ⟨hl',he''⟩ := hf hs ha hb he'
  obtain ⟨b⟩ := Seed.cover hw
  have hh := h.separated hw ht hw' hd he hk hs' hl b
  rw [show amplitudeSq i y.S γ = γ^2*(y.S^2/i.ε^4) by unfold amplitudeSq;ring] at hh ⊢
  exact (hh.total hl' he'' (site_sum φ W i y γ c b)).trans (hn hm hm')

end Residual

end Critical.Trajectory.FirstContact.Outer
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segReadSquareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual TwoLoop.Return Charge

theorem segment_read_square (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles) (B J : ℝ)
    {b : ℝ} (hb₀ : 0 < b) (hJ : 0 ≤ J) :
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w),
    A ≤ -w.1 → 1 ≤ A*h.data.g^2 → h.data.g^2 ≤ 64/A →
    ∀ {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
    h.Activation j (Real.exp (-b*A)) →
    |h.data.c-1| ≤ J*h.data.g^2/h.data.i.ε^2 →
    let a := h.contact hj.le hy
    h.data.i.ε^2 ≤ a.S → a.S^2/h.data.i.ε^4 ≤ A^(1/8:ℝ) →
    ∀ {N : ℝ}, 1 ≤ N → A ≤ 2*N →
    let F := Trajectory.probeValue (remainder (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i a h.data.g h.data.c)
    (∫ z, ‖Trajectory.centeredRead (Seed.product P) (F 0) z‖^2 ∂ν₀) ≤
        (root N*(amplitudeSq h.data.i a.S h.data.g)^2/16)^2 := by
  obtain ⟨D,E,C,κ,hD,hE,hC,hκ,h₁⟩ := segment_read_ready W φ ψ m hprof B
  obtain ⟨U,ρ,hU,hρ,h₂⟩ := rapid_free (Ω := ℕ → Ω) (δ := β)
  have hd₀ : 0 < D := by linarith only [hD]
  have hv : 0 ≤ segmentScale φ ψ := by unfold segmentScale; positivity
  have hc := charge_nn hv J
  let G := 2560*U*Residual.charge (segmentScale φ ψ) J
  let B₀ := replayCost q 2 B
  have hg : 0 ≤ G := by unfold G;positivity
  have hb : 0 ≤ B₀ := abs_nonneg _
  have hh := Residual.common_centered_initial (W := Seed.copy W 0) hd₀ (lt_min hκ hρ)
    (Residual.fullPrice E B₀ C β+G) 3 hv hJ q.setup.beta
  filter_upwards [h₁,small_sections q.setup.beta,segment_read_controlled W φ ψ m B J hb₀ hJ,hh,
    eventually_ge_atTop (1:ℝ)] with A hn hn' ht₀ hN h₅
  intro tₛ htₛ s w h hA hlo hhi j hj y hy hr hm a hu hx' N hM hM' F
  let r := Real.sqrt (time (-y))
  have hw : 0 < r := Real.sqrt_pos.mpr (time_pos (-y))
  have he : a.S=r^2 := (Real.sq_sqrt (time_pos (-y)).le).symm
  obtain ⟨hw',hπ⟩ := hn' _ (s.grid.onArc hj.le hy).short
  obtain ⟨hs,hf,ha⟩ := hn htₛ h hA hj hy hu hx'
  have ht' := ht₀ htₛ h hA hlo hhi hj.le hy hr hm hu hx'
  have hT := m.restoredTape_meas W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i s.grid j
  have h₃ := hf.localized (P := Seed.product P) hE.le hD hκ.le ha hT (h.read_exact hj.le hy)
  have hK : Residual.Rapid (a.a.shortGreen a.s) r U ρ :=
    h₂ hw hw' hπ h.cube a rfl he
  have h₄ := ht'.born_local hw he hU hK hT (restore_field W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i)
  have hcost := Residual.full_nn hE.le (mul_nonneg hb (zero_le_one.trans h₅)) hC q.setup.beta
  have h₆ := Residual.Local.diff
    (h₃.weaken hw hd₀ hcost le_rfl (min_le_left κ ρ))
    (h₄.weaken hw (by norm_num) hg (by linarith only [hD] : 4 ≤ D) (min_le_right κ ρ))
    (Residual.split (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (Seed.copy W 0) h.data.i a h.data.g h.data.c)
  exact hN hlo (sq_pos_of_pos h.data.g_positive) hhi
    (point_scale h.data hu hJ hm).1 hx' hM hM' hw hw' he (add_nonneg hcost hg)
    (total_growth hE.le hb hC q.setup.beta hg h₅) ht' hs h₆

end Room

open TwoLoop.Return

theorem segment_read_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ReadCost W (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B J N hu := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    (Room.segment_read_square W φ ψ m hprof B (2*|J|) q.beta (by positivity))
  filter_upwards [eventually_ge_atTop A₀,grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (Room.liftFactor q B))]
    with N hn hx hx' hj hf
  intro tₛ htₛ A θ s w hw p hp ha r X ℓ hQ a b Y
  let h := hw.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let j := s.grid.firstFace (Real.log σ)
  let v := h.contact r.bound r.arc
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hg,hg',-⟩ := h.plate_strength hp p
  obtain ⟨hl,hh,-⟩ := h.plate_physical hp p hx hx' hj hf ht
  have hm : |h.data.c-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    rw [Room.data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have he := h₀ A (hn.trans p.low) htₛ h hp.1 hg hg' hi r.arc ha hm hl hh p.positive.le p.high
  have hi' : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have hσ : v.S = (Real.exp (-(-w.1))*ℓ)^2 := by
    rw [ht]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hv : v.a = matrixHeat (G w.2.1) hQ := by
    have hz : h.data.G = G w.2.1 := (values h.pos w.2.1 h.inside).2.2
    exact (show matrixHeat h.data.G h.cube = matrixHeat (G w.2.1) hQ by congr 1)
  have hg₀ := h.data.g_positive
  have hc : h.data.g = w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1
  have ha₀ : h.data.c = w.2.1.1 := (values h.pos w.2.1 h.inside).1
  have hα : Outer.amplitudeSq h.data.i v.S h.data.g = (h.data.g*ℓ^2)^2 := by
    rw [Outer.amplitudeSq,hi',hσ]
    field_simp
    ring
  have hbase := zero_lt_one.trans p.positive
  have hh' : 0 < root N := Real.rpow_pos_of_pos hbase _
  have hpos : 0 ≤ root N*(h.data.g*ℓ^2)^4/16 := by positivity
  have hi₀ := Tangent.Origin.read_bound (a:=a) (b:=b) (c:=h.data.c) (P:=Seed.product P)
    (Seed.copy W 0) (Critical.TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) h.data.i v hQ hv hi' hσ.symm hg₀
    (div_nonneg q.setup.bound s.startTime_pos.le) (fun z => h.bounded r.bound (restore W z))
    hpos (by rw [hα,← pow_mul] at he; exact he)
  rw [hc,ha₀] at hi₀
  exact hi₀

end Gauge
end Critical.Shield.Method.Vary
