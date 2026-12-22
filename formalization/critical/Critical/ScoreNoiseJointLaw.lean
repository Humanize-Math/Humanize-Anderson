import Critical.ScoreNoiseJoint

/-!
# Joint law of the external variables and the physical tape

The external variable is retained in the output, including any auxiliary
randomness needed for a reference experiment. On each external section
we use the triangular change of variables, then integrate the sections.
-/
noncomputable section
namespace Critical.ScoreNoise.Replay
open PAM4D FixedMass MeasureTheory ProbabilityTheory Modes Readout Shield Shield.Method Seed
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
set_option maxHeartbeats 120000

variable {T Y : Type} [MeasurableSpace T] [MeasurableSpace Y]
  {P : ProbabilityMeasure T} {v : ℝ≥0}
  {β N τ : ℝ} {s : Setup β} {q : Parameters} {r : Mesh s N τ} {m : Method s}
  {j : ℕ} (b : Replay q m r j)
  (μ : Measure Y) [IsProbabilityMeasure μ] (F : Y → FieldSample) (hF : Measurable F)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure T)) (hv : v ≠ 0)

private theorem same_choice {X X' : Type} [MeasurableSpace X] [MeasurableSpace X']
    (l : Layer q X) (l' : Layer q X') (x : X × ℝ) (x' : X' × ℝ)
    (ht : l.t = l'.t) (hp : l.tests = l'.tests) (ha : l.heat = l'.heat)
    (hs : l.small = l'.small) (hw : l.wide = l'.wide) (he : l.pre.A x = l'.pre.A x') :
    l.signal.F x = l'.signal.F x' := by
  funext y
  simp only [Layer.signal,Probes.cappedChoice,Probes.cappedRun,ht,ha,hs,hw,he]
  refine congrArg (fun p : Probes => decision q.H q.d (Shield.score fun i =>
    Local.extended l'.heat (l'.pre.A x') l'.t q.δ (testing l'.wide y) (p.p i y))
    (Screen.rayleigh l'.heat (Screen.form (l'.pre.A x')) l'.t (testing l'.small y))) hp

private theorem same_smooth {X X' : Type} [MeasurableSpace X] [MeasurableSpace X']
    (l : Layer q X) (l' : Layer q X') (ρ : Density) (x : X × ℝ) (x' : X' × ℝ)
    (ht : l.t = l'.t) (hf : l.signal.F x = l'.signal.F x') (y : UnitTorus) :
    l.signal.smooth ρ l.sqrt_pos x y = l'.signal.smooth ρ l'.sqrt_pos x' y := by
  have hw : Real.sqrt l.t = Real.sqrt l'.t := congrArg Real.sqrt ht
  have he {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hh : u = v) : ρ.ρ hu = ρ.ρ hv := by
    subst v
    rfl
  rw [Choice.smooth,Choice.smooth,hf,he _ _ hw]

include hF in
theorem measurable_joint_predict (k : ℕ) (hk : k < j+1) :
    Measurable (fun z : Y × State ℕ (j+1) => (b.withRest (F z.1)).predict k hk z.2) := by
  let l := b.family F hF k hk
  let f (z : Y × State ℕ (j+1)) := ((z.1,sliceCode z.2.1 k hk.le),z.2.2)
  have hf : Measurable f :=
    (measurable_fst.prodMk ((measurable_sliceCode hk.le).comp measurable_snd.fst)).prodMk
      measurable_snd.snd
  apply Shield.measurable_field
  intro y
  have he (z : Y × State ℕ (j+1)) :
      (b.withRest (F z.1)).predict k hk z.2 y = l.signal.smooth m.d l.sqrt_pos (f z) y := by
    let b' := b.withRest (F z.1)
    let l' := b'.program.stages k hk
    change l'.signal.smooth m.d l'.sqrt_pos (pastCode z.2 k hk) y = _
    have hh : l'.pre.A (pastCode z.2 k hk) = l.pre.A (f z) := by
      rw [Sample.A,Sample.A]
      rfl
    have e := same_choice l' l (pastCode z.2 k hk) (f z) rfl rfl rfl rfl rfl hh
    exact same_smooth l' l m.d (pastCode z.2 k hk) (f z) rfl e y
  simp_rw [he]
  exact (l.signal.smooth_measurable m.d l.sqrt_pos y).comp hf

include hF in
theorem measurable_joint_residue (k : ℕ) (hk : k < j+1) :
    Measurable (fun z : Y × State ℕ (j+1) => (b.withRest (F z.1)).residue k hk z.2) :=
  ((measurable_decoded q _).comp
    ((measurable_pi_apply (⟨k,hk⟩ : Fin (j+1))).comp measurable_snd.fst)).sub
      (b.measurable_joint_predict F hF _ hk)

def undoFamily (z : Y × State ℕ (j+1)) := (b.withRest (F z.1)).undo z.2

include hF in
theorem measurable_undoFamily : Measurable (b.undoFamily F) := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.cases with
  | zero =>
    change Measurable (fun z : Y × State ℕ (j+1) => F z.1 + (z.2.2 : ℂ) • b.profile)
    exact (hF.comp measurable_fst).add
      ((Complex.continuous_ofReal.measurable.comp measurable_snd.snd).smul measurable_const)
  | succ k =>
    simp only [undoFamily,undo,Fin.cases_succ]
    exact (ContinuousMap.continuous_postcomp (X := UnitTorus) _).measurable.comp
      (b.measurable_joint_residue F hF k k.isLt)

def readJoint (z : External.Tape Y T × ℝ) : Y × Tape j :=
  (z.1.1,(b.withRest (F z.1.1)).readTape W (z.1.2,z.2))

def originalJoint (z : External.Tape Y T × ℝ) : Y × Tape j :=
  (z.1.1,(b.withRest (F z.1.1)).tape W (z.1.2,z.2))

private theorem same_test {n : ℕ} (a c : Program q ℕ n) (ha : a.ρ = c.ρ)
    (hp : a.points = c.points) (ht : ∀ k (hk : k < n), (a.stages k hk).t = (c.stages k hk).t) :
    a.protocol.test = c.protocol.test := by
  funext k
  simp only [Program.protocol]
  split
  · rename_i hk
    funext i
    rw [ha,hp]
    have he {t u : ℝ} (h : 0 < t) (h' : 0 < u) (heq : t = u) :
        c.ρ.φ.test h (c.points i) = c.ρ.φ.test h' (c.points i) := by
      subst u
      rfl
    exact he _ _ (congrArg Real.sqrt (ht k hk))
  · rfl

private theorem fixed_rest (f : FieldSample) (z : Space T) :
    (b.withRest f).program.protocol.fixed W (j+1) z = b.program.protocol.fixed W (j+1) z := by
  have h : (b.withRest f).program.protocol.test = b.program.protocol.test :=
    same_test (b.withRest f).program b.program rfl rfl (fun k hk =>
      ((b.withRest f).time k hk).trans (b.time k hk).symm)
  unfold Protocol.fixed Protocol.collect
  rw [h]

include hF in
theorem measurable_readJoint : Measurable (b.readJoint F W) := by
  have hp := (b.program.protocol.fixed_measurable W (j+1)).mono ((history T).le _) le_rfl
  have he : b.readJoint F W = fun z : External.Tape Y T × ℝ =>
      (z.1.1,b.undoFamily F (z.1.1,b.program.protocol.fixed W (j+1) (z.1.2,z.2))) := by
    funext z
    simp only [readJoint,readTape,Function.comp_apply,undoFamily,b.fixed_rest W]
  rw [he]
  exact measurable_fst.fst.prodMk ((b.measurable_undoFamily F hF).comp
    (measurable_fst.fst.prodMk (hp.comp (measurable_fst.snd.prodMk measurable_snd))))

include hF in
theorem measurable_originalJoint : Measurable (b.originalJoint F W) := by
  refine measurable_fst.fst.prodMk ?_
  apply measurable_pi_lambda
  intro i
  induction i using Fin.cases with
  | zero =>
    change Measurable (fun z : External.Tape Y T × ℝ => F z.1.1 + (z.2 : ℂ) • b.profile)
    exact (hF.comp measurable_fst.fst).add
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).smul measurable_const)
  | succ k =>
    simp only [tape,Fin.cases_succ]
    exact (m.d.φ.measurable_sample W _).comp ((measurable_pi_apply k.val).comp measurable_fst.snd)

private theorem mix_law {A : Type} [MeasurableSpace A] {n : ℕ} {R : ℝ}
    (f : Y → Line T n R)
    (hm : ∀ k < n, Measurable (fun z : (Y × (Fin k → T)) × ℝ => (f z.1.1).m k (z.1.2,z.2)))
    (hh : ∀ k < n, Measurable (fun z : (Y × (Fin k → T)) × ℝ => (f z.1.1).h k (z.1.2,z.2)))
    {a c : External.Tape Y T × ℝ → Y × A} (ha : Measurable a) (hc : Measurable c)
    (he : ∀ y, ((f y).run W hv).ν.map (a ∘ External.sectionAt y) =
      (Protocol.base P v).map (c ∘ External.sectionAt y)) :
    (External.bundle μ W hv f hm hh).ν.map a =
      ((μ.prod (Seed.product P : Measure (ℕ → T))).prod (gaussianReal 0 v)).map c := by
  let p := External.bundle μ W hv f hm hh
  ext E hE
  rw [Measure.map_apply ha hE,Measure.map_apply hc hE,p.joint,
    withDensity_apply _ (ha hE),← lintegral_indicator (ha hE)]
  have he' : Measurable ((a ⁻¹' E).indicator (fun z => ENNReal.ofReal (p.density z.1 z.2))) :=
    p.measurable.ennreal_ofReal.indicator (ha hE)
  rw [External.split_integral μ _ _ he', External.split μ _ _ (hc hE)]
  apply lintegral_congr
  intro y
  have hh' := congrArg (fun M => M E) (he y)
  have heA := ha.comp (External.measurable_sectionAt y)
  have heC := hc.comp (External.measurable_sectionAt y)
  change (((f y).run W hv).ν.map (a ∘ External.sectionAt y)) E =
    ((Protocol.base P v).map (c ∘ External.sectionAt y)) E at hh'
  rw [Measure.map_apply heA hE,Measure.map_apply heC hE,
    Process.joint,withDensity_apply _ (heA hE),← lintegral_indicator (heA hE)] at hh'
  exact hh'


theorem joint_tape_law :
    (b.process μ F hF W hv).ν.map (b.readJoint F W) =
      ((μ.prod (Seed.product P : Measure (ℕ → T))).prod (gaussianReal 0 v)).map
        (b.originalJoint F W) := by
  refine mix_law μ W hv (b.paths F W) (b.measurable_m F hF W) (b.measurable_h F hF W)
    (b.measurable_readJoint F hF W) (b.measurable_originalJoint F hF W) (fun y => ?_)
  let a := b.withRest (F y)
  have h := congrArg (Measure.map (fun x => (y,x))) (a.readTape_law W hv)
  rw [Measure.map_map measurable_prodMk_left (a.measurable_readTape W),
    Measure.map_map measurable_prodMk_left (a.measurable_tape W)] at h
  exact h

end Critical.ScoreNoise.Replay


