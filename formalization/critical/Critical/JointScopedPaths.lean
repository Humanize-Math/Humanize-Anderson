import Critical.JointScopedCross

/-! Initial cutoffs, recorded points and the interiors of the mass
comparisons can all be tested on a single family of physical courses. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)

variable (scope : Alarm.Course (Space Ω) m → Prop)

def ScopedStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ C r σ t : ℝ) (J : ℕ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)

  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.ScopedCross φ W d B s m mesh scope align p z (j+1) j ρ A (scale j) σ t J ∧
    q.ScopedCross φ W d B s m mesh scope align p z (j+1) (j+1) ρ A (scale j) σ t J) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let f := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { f with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.ScopedCross φ W d B s m mesh scope align p z j j ρ A (scale j) σ t J)

structure ScopedPaths : Prop where
  basis : m.ReadyBasis φ (q.L+1) B
  high : 103 < m.H
  single : q.SinglePath u
  pair : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
    ∃ (scope : Alarm.Course (Space Ω) m → Prop) (M : ℝ), 1 ≤ M ∧ 8*(10*s.setup.δ)*M < 1/100 ∧
      q.Sampled φ W u s m B R scope ∧ Alarm.PDEPaths W φ m (q.L+1) B scope M ∧
    ∃ (A δ ρ κ C r w : ℝ) (J : ℕ), 1 ≤ A ∧ 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < κ ∧ 0 < C ∧ 0 < r ∧
      20*r ≤ 1 ∧ Ladder.price (2*J) ≤ w ∧
    ∀ᶠ j in atTop, ∀ᶠ t in (Cutoff.approach u ×ˢ Cutoff.approach u),
      ∀ a a' : ℝ, |a| ≤ R → |a'| ≤ R →
        let p := q.record t.1 ((q.plan t.1).base + t.1.width*a)
        let z := q.record t.2 ((q.plan t.2).base + t.2.width*a')
        q.ScopedStep φ W d B s m mesh align scope p z j A δ ρ κ C r σ w J

variable {q φ W u d B s m mesh align}

theorem ScopedPaths.limits (h : q.ScopedPaths φ W u d B s m mesh align) :
    q.AlarmLimits φ W u s m B := by
  refine ⟨h.basis,h.high,?_⟩
  obtain ⟨_,_,hp⟩ := h.pair
  intro R hR
  obtain ⟨scope,M,hm,hM,h₁,h₂,_⟩ := hp R hR
  exact ⟨scope,M,hm,hM,h₁,h₂⟩

theorem ScopedPaths.profiles (h : q.ScopedPaths φ W u d B s m mesh align) :
    m.Profiles := by
  obtain ⟨_,_,_,_,_,hp⟩ := h.limits.tests 1 zero_lt_one
  exact hp.family.elim (fun f => f.profiles)

theorem ScopedPaths.history (h : q.ScopedPaths φ W u d B s m mesh align)
    (hT : TalentiSharpSobolev4) : q.HistoryPaths φ W u d B s m mesh align := by
  obtain ⟨σ,hσ,hp⟩ := h.pair
  refine ⟨h.single,σ,hσ,?_⟩
  intro R hR
  obtain ⟨scope,M,hm,hM,_,ha,A,δ,ρ,κ,C,r,w,J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,hh⟩ := hp R hR
  refine ⟨A,δ,ρ,κ,C,r,w,J,hA,hδ,hρ,hρ',hκ,hC,hr,hs,hw,?_⟩
  obtain ⟨T,ht⟩ := ha.uniform hT h.high hm hM
  have hu : q.UniformAlarms φ W d B s m scope T := by
    intro N i c x G hG hl hv
    exact (ht _ _ _ _ _ hl hv).1
  filter_upwards [hh,scale_tendsto.eventually (eventually_ge_atTop T)] with j hj htop
  have htop' := htop.trans (scale_mono (Nat.le_succ j))
  filter_upwards [hj] with t hp'
  intro a a' ha ha'
  obtain ⟨hy,h₂,h₃⟩ := hp' a a' ha ha'
  refine ⟨hy,fun h => ?_,fun h => ?_⟩
  · obtain ⟨hm,hx,hz⟩ := h₂ h
    exact ⟨hm,q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) j hu htop' hx,
      q.scoped_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hu htop' hz⟩
  · obtain ⟨hm,he,hd⟩ := h₃ h
    exact ⟨hm,he,q.scoped_cross φ W d B s m mesh scope align _ _ j j hu htop hd⟩

theorem ScopedPaths.clusters (h : q.ScopedPaths φ W u d B s m mesh align)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) :
    q.ClusterPaths φ W u d B s m mesh align :=
  (h.history hT).clusters hB h.profiles

end Critical.Trajectory.Chart
