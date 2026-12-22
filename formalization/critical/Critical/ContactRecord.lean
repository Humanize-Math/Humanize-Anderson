import Critical.ContactThreshold
import Critical.ContactLayer
import Critical.SamplingRecord

/-! Masked observables at a scalar stopping radius. The probability
inequality is used only at the layer under consideration. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (f : UnitTorusL2) (T : UnitTorusOperator)

def prefixLayer (hn : 0 < (⌊p.i.length⌋₊:ℝ)) (k : ℕ) :=
  m.live W φ p.i r B p.c p.kinetic (Readout.reference p) hn k

def prefixAlarm (x : ℝ) (hn : 0 < (⌊p.i.length⌋₊:ℝ)) (k : ℕ) :=
  ∀ t, (supply P).real (m.active W φ p.i r B p.c p.kinetic (Readout.reference p) hn k t) ≤
    deviation p.i x (micro (L+1) B p.i) (r.t (k+1))

theorem contact_record (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (basis : m.ReadyBasis φ (L+1) B)
    (a : m.ContactRange W φ q f K (L+1) B N p.i)
    (hq : Principal p.kinetic) (hβ : β ≤ 1) (hf : Trajectory.RealProbe f)
    (hT : HeatProfile T) (k : ℕ) (hk : k < r.k) {x : ℝ}
    (hx : |x| ≤ 2*β/1000) (ha : m.prefixAlarm W φ q p r x h.good.2.1.1 k) :
    ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∃ b : Cell (maskedScore (normalProduct (Seed.product P))
      (m.prefixLayer W φ q p r h.good.2.1.1 k) T p.g f)
        p₀ f p.g K β N, b.P = T := by
  let hn := h.good.2.1.1
  have pos : 0 ≤ deviation p.i x (micro (L+1) B p.i) (r.t (k+1)) :=
    (Real.exp_pos _).le
  obtain ⟨o,ho,hprob,hsize⟩ := active_length r k hk h.hl h.hb h.low h.high h.offset hx
    ⟨le_min zero_le_one pos,min_le_left _ _⟩ (min_le_right _ _)
  have hc : ((r.tiles k).n:ℝ) ≤ Real.exp (5*o.n) := by
    rw [hsize]
    exact cell_count r k hk h.hl h.hb h.low (zero_le_one.trans a.start) h.offset hβ
  obtain ⟨C,hC⟩ := a.constant
  let G := matrixCube_of_upper p.symm p.cube
  have hmass := point_mass p.size.length p.mass
  refine m.contact_layer W φ p.i r p.c hn k T f o G h.hl h.hb a.grid basis hq hmass hk
    p.kinetic_real hT (conjugation_probe hf) a.floor ho a.small a.large a.start
    (hsize.trans_le h.high) a.budget C hC hc (a.failures r k hk) ?_
  intro t
  rw [hprob]
  exact le_min ((measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one) (ha t)

end Critical.Shield.Method
