import Critical.ContactVolumeSupply
import Critical.ContactVolumeVariance
import Critical.ContactVolumeDeficit
import Critical.ContactLocalScan

/-! First contact from two unweighted integrals and the local
probability bound used by the activation scan. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ)

open Topology RealAxis.HeatSymbol



open Alarm.Mass Alarm.Mass.Force


structure LowOrders {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (t g : ℝ) (r : Contact.Rates) : Prop where
  first : radiusTime t *
    (∫ z, ‖tensor (I := Fin 1) (supply P) (courseField a j t) t z‖) ≤ g^(63/32:ℝ)
  pair : (∫ z, ‖tensor (I := Fin 2) (supply P) (courseField a j t) t z‖) ≤ r.L*g^2/2

structure TailRange where
  f : ℝ
  z : ℝ
  c : ℝ
  strength : 0 < f
  top : 0 < z
  rate : 0 < c

namespace Survey
variable {W φ q m} (d : Survey W φ q m L B) [StandardBorelSpace Ω] [Nonempty Ω]

include d in
theorem physical_bounds (rates : Contact.Rates) (e : TailRange) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) (x : ℝ),
      let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      let y := m.physicalContact W φ q p r h u ht hp hd
      LowOrders a P u.k (-u.s) p.g rates → NearPoints a P u.k (-u.s) e.f e.z K e.c →
        y.OriginBounds (Seed.product P) rates p.g := by
  obtain ⟨K,hK,hh⟩ := m.supply_reduced W φ q (L := L) (B := B) e.strength e.top e.rate
  obtain ⟨U,hU,hc⟩ := m.physical_cutoff W φ (L := L) (B := B) q 129
  have hβ := q.setup.beta
  have he : Tendsto (fun N => Real.exp (-2*β*N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*β))
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,hc,Trajectory.Chart.small_coupling (Stay.Source.weight_margin U),
    he.eventually (ge_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 2)))] with N hn hi hw hl
  intro p r h ht hp hd u x a y ho hs
  let b := m.atSection W φ q p r h u ht hp hd
  have hc := m.physical_control W φ q p r h ht hp hd u
  have hr := m.raw_covariant W φ q p r h u ht hp hd d.moving
  have h₁ := m.physical_tensor W φ q p r h ht hp hd (I := Fin 1) u x
  have h₂ := m.physical_tensor W φ q p r h ht hp hd (I := Fin 2) u x
  obtain ⟨hv,he'⟩ := y.pair_payment (Seed.product P) b rfl hr hc rates (u.short.trans hl)
    (by rw [h₂]; exact ho.pair)
  refine ⟨?_,hv,he',hn p r h ht hp hd u x hs⟩
  refine y.mean_payment (Seed.product P) b rfl hr hc p.g_positive hU (hi p r h ht hp hd u)
    (hw p.i p.size) ?_
  rw [h₁]
  exact ho.first

end Survey
end Critical.Shield.Method
