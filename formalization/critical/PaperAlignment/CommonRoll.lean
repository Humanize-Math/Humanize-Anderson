import PaperAlignment.CommonActual

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


open Topology
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1} {D₀ : Set ℝ} {f : ℝ → Trajectory.Body}
  {s : Gauge W φ m B N}

private theorem decision_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (a b : RealAxis.HeatSymbol) (j : ℕ)
    {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (x y : Sample (Space Ω))
    (he : a = b) (hu : t = t') (hn : n = n') (hv : x = y) :
    Sync.decision W m a j ht n x = Sync.decision W m b j ht' n' y := by
  subst b t' n' y
  rfl

theorem transfer_points (he : Sync a b) (hn : n = n') (ht : ∀ l ≤ i, a.r.t l = b.r.t l)
    (h : PaidPoints W b n' i) : PaidPoints W a n i := by
  intro j hj
  have hh : (sheet W a n j).m = (sheet W b n' j).m :=
    decision_eq W m a.a b.a j (a.r.pos _) (b.r.pos _) (a.pre j) (b.pre j)
      he.symbol (ht _ hj) hn (he.phase _ (fun l hl => ht l (hl.trans hj.le)))
  unfold PointwisePrice
  rw [hh,ht _ hj]
  exact h j hj

theorem ActualPrices.interior (h : ActualPrices W φ m B J A hσ hu M)
    (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (ht : t < -β*M)
    (hf : Face (s.rolling M x) t i)
    (hc : StrictPrefix (s.rolling M x) P i t A) :
    ∃ y, PricedEntry W (s.rolling M x) i ⌊N⌋₊ M t y hσ hu := by
  obtain ⟨s'⟩ := h.1
  obtain ⟨hf',hh⟩ := rolling_face s s' x hl he ht hf
  have ha := s.rolling_sync s' x hl he
  obtain ⟨y,hy⟩ := h.2 s' x i t hx hf' (hc.transfer ha hf hf' hh)
  have hn : (⌊N⌋₊:ℝ) = ⌊(s'.sample x).i.length⌋₊ := by rw [s'.at_length,he]
  have hv : M ≤ (⌊N⌋₊:ℝ)+1 := by rw [←he]; exact (Nat.lt_floor_add_one M).le
  have hz := hy.solution
  have he' : Solution (s.rolling M x) i t y :=
    ⟨hz.symbol.trans ha.symbol.symm,hz.phase.trans (ha.phase i hh).symm,
      hz.time,hz.short,hz.unit,hz.potential⟩
  refine ⟨y,rolling_schedule s x hl hv,hf,he',hy.ready,transfer_points ha hn hh hy.points,?_⟩
  intro u r hr hf' hg
  rw [ha.start] at hf'
  exact hy.rms u r hr hf' hg

theorem point_moving (s : Gauge W φ m B N) (hf : ContinuousOn f D₀)
    (hl : ∀ l ∈ D₀, N ≤ l) (hu : ∀ l ∈ D₀, l ≤ (⌊N⌋₊:ℝ)+1)
    (hs : ∀ l ∈ D₀, Trajectory.Body.Safe β J l (f l))
    (hd : D₀.Countable) (hj : j < s.grid.k) (u : UnitTorus) :
    ContinuousOn (fun l => ∫ z,
      (sheet W (s.rolling l (f l)) ⌊N⌋₊ j).m z u ∂supply P) D₀ := by
  let c l := s.rolling l (f l)
  let p := s.path id f hf hl hs
  have he (l) (_ : l ∈ D₀) : ((c l).pre j).ref.D = (p.ref l).D := by
    let d := s.baseAt l (f l)
    have hh := (m.rule W s.grid (c l).a ⌊N⌋₊).principal s.grid s.rolling_good.2.1.1 d j
    exact congrArg Modes.Kinetic.D hh
  have hcont : Continuous (fun g : C(UnitTorus,ℝ) => g u) := by fun_prop
  apply continuousOn_of_dominated (bound := fun _ => 1)
  · intro l _
    letI : MeasurableSpace C(UnitTorus,ℝ) := borel _
    letI : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩
    exact (hcont.measurable.comp
      (sheet W (c l) ⌊N⌋₊ j).m_meas).aestronglyMeasurable
  · intro l _
    refine .of_forall fun z => ?_
    have hr := (sheet W (c l) ⌊N⌋₊ j).range z u
    rw [Real.norm_of_nonneg hr.1]
    exact hr.2
  · exact integrable_const _
  filter_upwards [s.rolling_phases id f continuousOn_id hf hl hu hs hd hj.le] with z hz
  have hg (l) (h : l ∈ D₀) := s.rolling_lower (hs l h) (hl l h) (hu l h) hj.le z _
    (s.grid.step j hj).1 (s.grid.drift j hj).2
  exact hcont.comp_continuousOn
    (p.amplitude W m s.grid ⌊N⌋₊ j (b := fun l => (c l).pre j) z he hz hg)

end Critical.Shield.Reset
