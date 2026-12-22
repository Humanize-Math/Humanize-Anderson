import Critical.AlarmHalfMesh

/-! The cutoff, auxiliary noise, probes and potential at a given
physical radius are unchanged by extending the mesh. -/
noncomputable section
namespace Critical.Shield.Method.Half
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmHalfStateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ} {s : Mesh q.half.setup M τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)} {s₁ : Mesh q.half.setup M (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


private def once (u : Sample (Space Ω)) {t : ℝ} (ht : 0 < t)
    {D : ℝ} (hD : 0 ≤ D) (hn : 0 < n) (f : Space Ω → C(UnitTorus, ℝ))
    (hf : @Measurable _ _ _ (borel _) f)
    (hu : ∀ z x, f z x ∈ Set.Icc (0:ℝ) 1) : Sample (Space Ω) :=
  let v := (cover (Real.sqrt_pos.mpr ht)).some
  let c : CellsData (Space Ω) v.n := ⟨v.label,v.meas,f,hf,hu⟩
  let l : CutLayer (Space Ω) v.n :=
    { start := u
      M := D
      t := t
      σ := t/n^2
      amplitude := hD
      time := ht
      pos := div_pos ht (sq_pos_of_pos hn)
      χ := (c.dose ht).χ
      measurable := (c.dose ht).measurable
      range := (c.dose ht).range
      K := (c.dose ht).K
      mask := (c.dose ht).mask
      empty := (c.dose ht).empty
      meas := (c.dose ht).meas }
  l.sample (fun _ => true)

private theorem once_eq (u : Sample (Space Ω)) {t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    {D : ℝ} (hD : 0 ≤ D) (hn : 0 < n) {f g : Space Ω → C(UnitTorus, ℝ)}
    (hf : @Measurable _ _ _ (borel _) f) (hg : @Measurable _ _ _ (borel _) g)
    (hf' : ∀ z x, f z x ∈ Set.Icc (0:ℝ) 1) (hg' : ∀ z x, g z x ∈ Set.Icc (0:ℝ) 1)
    (he : t = v) (he' : f = g) : once u ht hD hn f hf hf' = once u hv hD hn g hg hg' := by
  subst v g
  rfl

variable (W m) (a : RealAxis.HeatSymbol) (hn' : 0 < n) (u : Sample (Space Ω))

private def signal (j : ℕ) {t : ℝ} (ht : 0 < t) (n : ℝ) :=
  let w := Real.sqrt t
  (Frozen.guarded (m.probes w) u a (sensorRef q.setup a) ht (m.width.B*w) (m.C*n*w) m.H (10*q.setup.δ)).mask
    m.d (Real.sqrt_pos.mpr ht) (fun z : Space Ω => aux m.d.φ W j n w z.1)

private theorem signal_eq (j : ℕ) {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (n : ℝ) (he : t = v) :
    signal m W a u j ht n = signal m W a u j hv n := by subst v; rfl

theorem update (he : r.t (j+1) = s.t (j+1)) :
    (m.rule W r a n).update r hn' j u = (m.half.rule W s a n).update s hn' j u :=
  once_eq u (r.pos _) (s.pos _) q.setup.nonneg hn' (m.measurable W r a n j u)
    (m.half.measurable W s a n j u) (m.range W r a n j u) (m.half.range W s a n j u) he
    (signal_eq m W a u j (r.pos _) (s.pos _) n he)

theorem state (hM : M ≤ 2*N) (hj : j < r.k) :
    (m.rule W r a n).state r hn' u j = (m.half.rule W s a n).state s hn' u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Rule.state,Rule.state,ih (Nat.lt_of_succ_lt hj)]
    exact update (r := r) (s := s) m W a hn' _ (common r s hM hj).2

theorem pre (hM : M ≤ 2*N) (hj : j < r₁.k) :
    (physical W φ m L B N ρ c x hG hn r₁).pre j =
      (physical W φ m.half L B M ρ c x hG hn s₁).pre j := by
  let d := sample φ (Seed.copy W 0) B ρ c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := m.rule W r₁ a ⌊ρ.length⌋₊
  let g := m.half.rule W s₁ a ⌊ρ.length⌋₊
  change (f.flow r₁ hn d).before d j = (g.flow s₁ hn d).before d j
  rw [Rule.before,Rule.before]
  exact state (r := r₁) (s := s₁) m W a hn d hM hj

end Critical.Shield.Method.Half
