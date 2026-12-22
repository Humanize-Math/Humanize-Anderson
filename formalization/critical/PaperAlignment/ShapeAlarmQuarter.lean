import PaperAlignment.ShapeAlarmEighth
import PaperAlignment.ShapeRadialInward
import Critical.ContactClusterPrice

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeAlarmQuarter : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
open Alarm Topology RealAxis.HeatSymbol

open TwoLoop.Return.FinitePart (segment)

theorem segment_quarter_locality (hprof : m.Profiles) :
    ∃ A C c : ℝ, 1 ≤ A ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1),
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start (segment φ ψ t₀ ht₀) (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let j := u.k-1
      let w := Real.sqrt (time u.s)
      let y := m.tapeContact W (segment φ ψ t₀ ht₀) q p r h ht hp hd u j
      m.padding (segment φ ψ t₀ ht₀) p.i r j ≤ A*w ∧ LocalKernel (y.rawKernel (le_refl (1/4:ℝ))) w A C c := by
  obtain ⟨D,H,c,hD,hH,hc,hf⟩ := m.common_tape_forms W q (L := L) (B := B) hprof
  have hb : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨U,b,hU,hb',hs⟩ := Contact.quarter_decay (Ω := Bool) q.setup.beta hb
  obtain ⟨V,d,hV,hd',hv⟩ := Contact.quarter_comparison (Ω := Bool) q.setup.beta hb hH hc
  let A := max D (m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (L+1) B)
  refine ⟨A,U+V,min b d,hD.trans (le_max_left _ _),by positivity,by positivity,?_⟩
  filter_upwards [hf,small_sections q.setup.beta] with N hN hn
  intro t₀ ht₀ p r h ht hp hd u j w y
  have hw : 0 < w := Real.sqrt_pos.mpr (time_pos u.s)
  have he : y.S = w^2 := (Real.sq_sqrt (time_pos u.s).le).symm
  obtain ⟨hu,hπ⟩ := hn _ u.short
  let hG := matrixCube_of_upper p.symm p.cube
  have hk := m.prepared_tape W (segment φ ψ t₀ ht₀) q p r h ht hp hd u j
  refine ⟨(m.prior_padding W (segment φ ψ t₀ ht₀) q p r h u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le),y.raw_measurable _,?_,?_⟩
  · intro z x v
    let f := fun _ : Bool => z
    have hh := hs hw hu hπ hG (y.duo f) true rfl he (hk z) x v
    rw [y.duo_read] at hh
    dsimp only [f] at hh
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ w^4)).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 4 hw.ne'),neg_mul]
    exact mul_le_mul (le_add_of_nonneg_right hV.le) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))))
      (Real.exp_pos _).le (by positivity)
  · intro R hr z t x hx v
    have hr' := (mul_le_mul_of_nonneg_right (le_max_left D (m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (L+1) B)) hw.le).trans hr
    have h₀ := (mul_pos (zero_lt_one.trans_le hD) hw).le.trans hr'
    let f := fun a : Bool => if a then z else t
    have hj := hv hw hu hπ hG (y.duo f) rfl he true false (hk z) (hk t) h₀
      (hN (segment φ ψ t₀ ht₀) p r h ht hp hd u hr' hx) (z := v)
    rw [y.duo_read,y.duo_read] at hj
    refine hj.trans ?_
    exact mul_le_mul (le_add_of_nonneg_left hU) (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))))
      (Real.exp_pos _).le (by positivity)

open Stay.Source.EndpointKernel Cluster

theorem segment_quarter_clusters (hprof : m.Profiles) :
    ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1),
    ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start (segment φ ψ t₀ ht₀) (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W (segment φ ψ t₀ ht₀) q p r h u ht hp hd
      Clusters (Seed.product P) (y.originDensity (Seed.product P) (le_refl (1/4:ℝ)))
        (Real.sqrt y.S) b M := by
  obtain ⟨A,C,c,hA,hC,hc,h⟩ := m.segment_quarter_locality W φ ψ q (L := L) (B := B) hprof
  have hs := Slots.span_pos (Fin 4)
  have hu := Slots.prefactor_nonneg (Fin 4) A c
  refine ⟨c/Slots.span (Fin 4)/(7*254),Slots.prefactor (Fin 4) A c*(2*C)^4,
    by positivity,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro t₀ ht₀ p r h ht hp hd u y
  let j := u.k-1
  let T := m.restoredTape W (segment φ ψ t₀ ht₀) p.i r j
  obtain ⟨ha,hk⟩ := hN ht₀ p r h ht hp hd u
  have hv : SpatialSplit (Seed.product P : Measure (ℕ → Ω)) T (A*Real.sqrt y.S) := by
    intro I _ l x R hr hle
    exact m.spatial_split W (segment φ ψ t₀ ht₀) p.i r j (prior_index W (segment φ ψ t₀ ht₀) q p r h u) l x hr (ha.trans hle)
  rw [m.quarter_centered W (segment φ ψ t₀ ht₀) q p r h ht hp hd u]
  exact hk.clusters (Seed.product P) T (Real.sqrt_pos.mpr y.positive) hc hC.le
    (zero_lt_one.trans_le hA) (m.restoredTape_meas W (segment φ ψ t₀ ht₀) p.i r j) hv

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem segment_quarter_price (f : Family m) :
    ∀ᶠ N in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start (segment φ ψ t₀ ht₀) (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W (segment φ ψ t₀ ht₀) q p r h u ht hp hd
      y.ReducedPoint (Seed.product P) (le_refl (1/4:ℝ)) p.g →
      connectedPrice (Seed.product P) (y.originDensity (Seed.product P) (le_refl (1/4:ℝ))) ≤
        p.g^(63/16:ℝ)*y.S^6 := by
  obtain ⟨b,M,hb,hM,he⟩ := m.segment_quarter_clusters W φ ψ q (L := L) (B := B) f.profiles
  filter_upwards [he,Trajectory.Chart.small_coupling
    (Contact.reduced_four (Q := Seed.product P) hb hM)] with N hN hn
  intro t₀ ht₀ p r h ht hp hd u y hh
  exact hn p.i p.size y (m.atSection W (segment φ ψ t₀ ht₀) q p r h u ht hp hd) (le_refl (1/4:ℝ))
    (m.raw_covariant W (segment φ ψ t₀ ht₀) q p r h u ht hp hd f.moving) hh (hN ht₀ p r h ht hp hd u)


end Critical.Shield.Method
end
