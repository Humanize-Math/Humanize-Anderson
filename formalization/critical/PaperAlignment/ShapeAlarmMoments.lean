import PaperAlignment.ShapeAlarmQuarter
import Critical.ContactVolumeBounds

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmMoments : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
open Alarm Topology RealAxis.HeatSymbol

open TwoLoop.Return.FinitePart (segment)
open Alarm.Mass Alarm.Mass.Force
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem common_physical_bounds (d : Family m) (rates : Contact.Rates) (e : TailRange) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ φ : UnitTorusMollifier,
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r) (x : ℝ),
      let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      let y := m.physicalContact W φ q p r h u ht hp hd
      LowOrders a P u.k (-u.s) p.g rates → NearPoints a P u.k (-u.s) e.f e.z K e.c →
        y.OriginBounds (Seed.product P) rates p.g := by
  obtain ⟨K,hK,hh⟩ := m.common_supply_reduced W q (L := L) (B := B) e.strength e.top e.rate
  obtain ⟨U,hU,hc⟩ := m.common_physical_cutoff W (L := L) (B := B) q 129
  have hβ := q.setup.beta
  have he : Tendsto (fun N => Real.exp (-2*β*N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*β))
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,hc,Trajectory.Chart.small_coupling (Stay.Source.weight_margin U),
    he.eventually (ge_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 2)))] with N hn hi hw hl
  intro φ p r h ht hp hd u x a y ho hs
  let b := m.atSection W φ q p r h u ht hp hd
  have hc := m.physical_control W φ q p r h ht hp hd u
  have hr := m.raw_covariant W φ q p r h u ht hp hd d.moving
  have h₁ := m.physical_tensor W φ q p r h ht hp hd (I := Fin 1) u x
  have h₂ := m.physical_tensor W φ q p r h ht hp hd (I := Fin 2) u x
  obtain ⟨hv,he'⟩ := y.pair_payment (Seed.product P) b rfl hr hc rates (u.short.trans hl)
    (by rw [h₂]; exact ho.pair)
  refine ⟨?_,hv,he',hn φ p r h ht hp hd u x hs⟩
  refine y.mean_payment (Seed.product P) b rfl hr hc p.g_positive hU (hi φ p r h ht hp hd u)
    (hw p.i p.size) ?_
  rw [h₁]
  exact ho.first

/-- The constants bounding the connected term and the sharp pointwise event
are common to every member of the segment, before the physical length is chosen. -/
theorem segment_moments (d : Family m) (rates : Contact.Rates) (e : TailRange)
    {A : ℝ} (hA : 2*(4+2*rates.L*Stay.greenCost rates.c) ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1),
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start (segment φ ψ t₀ ht₀) (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (j : ℕ) (hj : j ≤ r.k) (t : ℝ) (he : t ∈ r.arc j),
      let χ := segment φ ψ t₀ ht₀
      let a := Vary.course W χ q m p r h p.c
      let u := r.onArc hj he
      |m.track W χ q p r h j t| ≤ A*p.g^2 + p.g^2 →
      LowOrders a P j t p.g rates → NearPoints a P j t e.f e.z K e.c →
      Nonempty ((m.physicalContact W χ q p r h u ht hp hd).ArcMoments (Seed.product P)
        (m.atSection W χ q p r h u ht hp hd) p.g rates.K (A*p.g^2)) := by
  obtain ⟨K,hK,hs⟩ := m.common_physical_bounds W q (B := B) (L := L) d rates e
  obtain ⟨U,hU,hc⟩ := m.common_physical_cutoff W (L := L) (B := B) q 129
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,hc,m.segment_quarter_price W φ ψ q (L := L) (B := B) d,
    Trajectory.Chart.small_coupling (Contact.origin_moments (Q := Seed.product P) hU rates A)]
    with N hb hU' hQ hn
  intro t₀ ht₀ p r h ht hp hd j hj t he χ a u h₃ hl htail
  have hh := hb χ p r h ht hp hd u (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
  have ho : (m.physicalContact W χ q p r h u ht hp hd).OriginBounds (Seed.product P)
      rates p.g := by
    apply hh
    · rw [show -u.s = t from neg_neg _]
      exact hl
    · rw [show -u.s = t from neg_neg _]
      exact htail
  rw [m.track_value W χ q p r h ht hp hd hj he] at h₃
  exact hn p.i p.size _ (m.atSection W χ q p r h u ht hp hd) rfl
    (m.raw_covariant W χ q p r h u ht hp hd d.moving)
    (mul_le_mul_of_nonneg_right hA (sq_nonneg _)) h₃ (hU' χ p r h ht hp hd u) ho
    (hQ ht₀ p r h ht hp hd u ho.reduced)

end Critical.Shield.Method
end
