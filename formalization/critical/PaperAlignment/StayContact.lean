import PaperAlignment.StayInterior
import Critical.ContactUniform

noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate

theorem conjugation_probe_three {f : UnitTorusL2} (hf : StayProbe f) :
    unitTorusL2Conjugation f = f := by
  apply Lp.ext
  filter_upwards [unitTorusL2Conjugation_coe f,hf.1] with x hx h
  exact hx.trans (Complex.conj_eq_iff_im.mpr h)

end Critical.Trajectory.FirstContact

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

theorem contact_record_three (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (basis : m.ReadyBasis φ (L+1) B)
    (a : m.ContactRange W φ q f K (L+1) B N p.i)
    (hq : Principal p.kinetic) (hβ : β ≤ 1) (hf : StayProbe f)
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
    p.kinetic_real hT (conjugation_probe_three hf) a.floor ho a.small a.large a.start
    (hsize.trans_le h.high) a.budget C hC hc (a.failures r k hk) ?_
  intro t
  rw [hprob]
  exact le_min ((measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one) (ha t)

end Critical.Shield.Method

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

theorem reached_sites_three (f : UnitTorusL2) (T : UnitTorusOperator)
    (basis : m.ReadyBasis φ (L+1) B)
    (a : m.ContactRange W φ q f K (L+1) B N p.i)
    (hq : Principal p.kinetic) (hf : StayProbe f)
    (hT : HeatProfile T) (k : ℕ) (hk : k < r.k) {x : ℝ}
    (hx : |x| ≤ 2*β/1000) (ha : m.prefixAlarm W φ q p r x h.good.2.1.1 k) :
    ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∃ b : Cell (maskedScore (Seed.product P)
      (m.reached W φ q p r h k) T p.g f) p₀ f p.g K β N, b.P = T := by
  rw [reached,m.restored_mean W φ p.i r B p.c p.kinetic (Readout.reference p)
    h.good.2.1.1 k f hT p.g_positive]
  exact m.contact_record_three W φ q p r f T h basis a hq q.setup.short hf hT k hk hx ha

end Critical.Shield.Method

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

variable (u : SectionAt r) (f : UnitTorusL2)
  (basis : m.ReadyBasis φ (L+1) B)
  (a : m.ContactRange W φ q f K (L+1) B N p.i)
  (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
  (hf : StayProbe f) (hK : q.setup.loss.K ≤ K)

def stopAt_three {x : ℝ} (ha : m.PrefixSafe W φ q p r h u x) :
    Stopped p φ (Seed.copy W 0)
      (m.physicalContact W φ q p r h u a.grid.fits hp hd) f K where
  m := u.k
  cells k := (r.tiles k).n
  layer := m.reached W φ q p r h
  bad := exceptionSet W φ p B
  meas := exception_measurable W φ p B
  rare := exception_bound W φ q p h
  initial := ae_of_all _ fun z => m.reached_start W φ q p r h z
  join k _ := m.reached_join W φ q p r h k
  last := rfl
  count := (Nat.cast_le.mpr u.stop).trans (r.count.trans
    (mul_le_mul_of_nonneg_right hK (zero_le_one.trans a.start)))
  sites k hk := m.reached_sites_three W φ q p r h f _ basis a hp hf
    (matrix_profile p.G (matrixCube_of_upper p.symm p.cube) u.s)
    k (hk.trans_le u.stop) ha.1 (ha.2 k hk)

end Critical.Shield.Method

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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (u : SectionAt r) (f : UnitTorusL2)
  (basis : m.ReadyBasis φ (L+1) B)
  (a : m.ContactRange W φ q f K (L+1) B N p.i)
  (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
  (hf : StayProbe f) (hK : q.setup.loss.K ≤ K)

  (hm : MovingProbes m)

include hm in
theorem stop_shifts_three {x : ℝ} (ha : m.PrefixSafe W φ q p r h u x) :
    (m.stopAt_three W φ q p r h u f basis a hp hd hf hK ha).Shifts := by
  refine ⟨fun k _ z => χ_shift (r.t (k+1)) z,fun z => ?_⟩
  obtain ⟨π,h₁,h₂,hπ⟩ := m.coupled_tape W φ p.i r u.k z
  refine ⟨π,h₁,h₂,?_⟩
  let T := m.data W φ p.i r u.k
  let hn := h.good.2.1.1
  let d := p.kinetic
  let D := Readout.reference p
  have ht : Transports z d.D d.D := transport_matrix (matrixCube_of_upper p.symm p.cube) z
  filter_upwards [hπ] with w hw
  change move z (T (restore W w.1)) = T (restore W w.2) at hw
  constructor
  · intro v
    have hv : p.translateDomain z v = relocate z v := by
      apply Subtype.ext
      rw [p.translateDomain_coe,relocate_coe]
    let b := m.startAt p.i r B p.c d D hn u.k 0
    have H (l : ℕ → Ω) : b.A (T (restore W l)) = (m.reached W φ q p r h 0).start.A l :=
      m.same_start W φ p.i r B p.c d D hn u.k 0 (Nat.zero_le _) _
    change (m.reached W φ q p r h 0).start.A w.2 _ =
      torusTranslationIsometry z ((m.reached W φ q p r h 0).start.A w.1 v)
    rw [hv,← H,← H,← hw]
    exact (hm.replay r D hn u.k p.i B p.c d z (T (restore W w.1)) ht 0).2 v
  · intro k hk
    let l := m.staged p.i r B p.c d D hn u.k k
    let e : Cells.Mask (r.tiles k).n := fun _ => true
    have H (v : ℕ → Ω) : l.K e (T (restore W v)) = (m.reached W φ q p r h k).K e v :=
      m.full_replay W φ p.i r B p.c d D hn u.k (k := k) (Nat.le_of_lt hk) _
    change (m.reached W φ q p r h k).K e w.2 =
      torusTranslateOperator z ((m.reached W φ q p r h k).K e w.1)
    rw [← H,← H,← hw]
    exact m.replay_shift p.i r B p.c d D hn u.k z (T (restore W w.1)) k hm ht

end Critical.Shield.Method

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

variable [StandardBorelSpace Ω] [Nonempty Ω]

include h in
theorem hit_evidence_three {f : UnitTorusL2} (hf : StayProbe f)
    (basis : m.ReadyBasis φ (L+1) B) (hm : MovingProbes m)
    (a : m.ContactRange W φ q f K (L+1) B N p.i)
    (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
    (hK : q.setup.loss.K ≤ K)
    (cost : 2*Real.exp (1/2)+1+auxCost_three f (contactBound β) ≤ K)
    (hh : m.Hit W φ q B K p) {R : (ℕ → Ω) → UnitTorusOperator}
    (he : R =ᵐ[(Seed.product P : Measure (ℕ → Ω))] RecordContour.original p φ (Seed.copy W 0)) :
    Nonempty (KernelEvidence_three φ (Seed.copy W 0) f R p.g K β) := by
  obtain ⟨r,u,x,hh⟩ := hh
  obtain ⟨ha,⟨hs⟩⟩ := hh h a.grid.fits hp hd
  refine ⟨⟨N,L,p,rfl,he,m.physicalContact W φ q p r h u a.grid.fits hp hd,
    m.stopAt_three W φ q p r h u f basis a hp hd hf hK ha,?_,u.short,cost,p.G,
    matrixCube_of_upper p.symm p.cube,rfl,hs⟩⟩
  exact m.stop_shifts_three W φ q p r h u f basis a hp hd hf hK hm ha

end Critical.Shield.Method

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
variable [StandardBorelSpace Ω] [Nonempty Ω]

def EvidenceOn_three (L B K : ℝ) (f : UnitTorusL2) (N : ℝ) : Prop :=
  ∀ p : Record.Point N L, matrixCube p.G (1/16) → m.Hit W φ q B K p →
    ∀ R, R =ᵐ[(Seed.product P : Measure (ℕ → Ω))] RecordContour.original p φ (Seed.copy W 0) →
      Nonempty (KernelEvidence_three φ (Seed.copy W 0) f R p.g K β)

theorem at_large_lengths_three (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {L K : ℝ} (q : Plan β) (m : Method q.setup) (f : UnitTorusL2),
      0 ≤ L → 88 ≤ K → q.setup.loss.K ≤ K → β ≤ 10*q.δ →
      2*Real.exp (1/2)+1+auxCost_three f (contactBound β) ≤ K →
      StayProbe f → MovingProbes m → m.ReadyBasis φ (L+1) B →
    ∀ᶠ N in atTop, m.EvidenceOn_three W φ q L B K f N := by
  obtain ⟨B₀,_,h₀⟩ := start_large (β := β) φ (Seed.copy W 0)
  filter_upwards [eventually_ge_atTop B₀,contact_ranges W φ] with B hB hb
  intro L K q m f hL hK hk hd cost hf hm basis
  have hl : 0 ≤ L + 1 := by positivity
  obtain ⟨T,ht⟩ := h₀ B hB q.setup (L+1) hl
  filter_upwards [eventually_ge_atTop T,hb q m f hl hK basis] with N hN ha
  intro p hp hh R hR
  have lo : N ≤ p.i.length := p.size.length.ge
  have hi : p.i.length ≤ 2*N := by linarith only [p.i.length_pos,p.size.length]
  have hc : Record.Corridor p.i.length p.i := by rw [p.size.length]; exact p.size
  exact m.hit_evidence_three W φ q p (ht _ hN p.i lo hi p.size.strength) hf basis hm (ha p.i lo hi hc)
    (recorded_principal p hp) hd hk cost hh hR

end Critical.Shield.Method

