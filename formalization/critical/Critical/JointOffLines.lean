import Critical.JointOffCross

/-! Uniform off-ball bounds apply to all necessary mass segments,
including the final segment from the microscopic cutoff. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield Shield.Method Modes Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (scope : Alarm.Course (Space Ω) m → Prop)
  (align : ℕ → Record.Box → Record.Box → ℝ)

def OffOriginal (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (f : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  let F := q.physicalMean φ W d B s m mesh (j+1) i 1
  (∀ (hi : Record.Corridor i.length i) (hx : |x| ≤ q.L*Real.exp (2*i.length))
      (hr : Nonempty (Seed.Mesh s.setup (scale (j+1)) (Seed.micro (q.L+1) B i)))
      (hn : 0 < (⌊i.length⌋₊:ℝ)),
    q.OffMass φ W d B s m mesh (q.terminalPoint i x hi hx) (j+1) hr hn scope
      (q.plan i).base q.η (scale j) a f) ∧
  Secant.Held (F (q.plan i).base) (q.unscaled d (j+1) (p (j+1))) C (scale j) (2*q.massRate) ∧
  Secant.Held (F x) (q.unscaled d (j+1) (z (j+1))) C (scale j) (2*q.massRate)

def OffAdjacent (i : Cutoff) (x : ℝ) (j : ℕ) (C a : ℝ) (f : ℕ) : Prop :=
  let p := q.record i (q.plan i).base
  let z := q.record i x
  |q.trackMass align i x (j+1)| ≤ q.L*Real.exp (2*scale (j+1)) ∧
  q.OffCross φ W d B s m mesh scope align p z (j+1) j q.η C (scale j) q.massRate a f ∧
  q.OffCross φ W d B s m mesh scope align p z (j+1) (j+1) q.η C (scale j) q.massRate a f ∧
  (j+1 = i.last → q.OffOriginal φ W d B s m mesh scope i x j C a f)

def OffStep (p z : ℕ → Record.Box) (j : ℕ) (A δ ρ κ C r σ t : ℝ) (f : ℕ) : Prop :=
  let Y := Record.Box.records.coordinates.Y p z
  let G := fun k => Record.Box.coordinates (z k) - Record.Box.coordinates (p k)

  let V := Seed.copy W 0
  LinearFlow.Comparison (Y j) (Y (j+1)) (G j) (G (j+1)) A (scale j) δ κ ∧
  (Secant.weight (scale j) (Y (j+1)) (G (j+1)) ≤ Real.exp (-κ*scale j/2) →
    |align (j+1) (p (j+1)) (z (j+1))| ≤ q.L * Real.exp (2*scale (j+1)) ∧
    q.OffCross φ W d B s m mesh scope align p z (j+1) j ρ A (scale j) σ t f ∧
    q.OffCross φ W d B s m mesh scope align p z (j+1) (j+1) ρ A (scale j) σ t f) ∧
  (Secant.weight (scale j) (Y j) (G j) ≤ Real.exp (-κ*scale j/2) →
    let base := q.point j (z j)
    let x := align j (p j) (z j)
    ∃ hm : |x| ≤ q.L * Real.exp (2*scale j),
      let a : Record.Point (scale j) q.L := { base with c := x, mass := hm }
      RealAxis.Resets φ V ((q.point j (p j)).law φ V) (a.law φ V) (scale j) C r ∧
      q.OffCross φ W d B s m mesh scope align p z j j ρ A (scale j) σ t f)

variable {q φ W d B s m mesh scope align} {i : Cutoff} {x C a ρ A δ κ r σ κ₀ : ℝ}
  {j f : ℕ} {p z : ℕ → Record.Box}

theorem OffAdjacent.ball (h : q.OffAdjacent φ W d B s m mesh scope align i x j C a f)
    (hu : q.OffEstimate φ W d B s m scope κ₀ (scale j))
    (hv : q.OffEstimate φ W d B s m scope κ₀ (scale (j+1))) :
    q.BallAdjacent φ W d B s m mesh scope align i x j C a κ₀ κ₀ f := by
  refine ⟨h.1,q.off_cross φ W d B s m mesh scope align _ _ (j+1) j
      hu h.2.1,
    q.off_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hv h.2.2.1,?_⟩
  intro eq
  have he := h.2.2.2 eq
  refine ⟨?_,he.2⟩
  intro hr hx hr' hn
  exact q.off_mass φ W d B s m mesh (q.terminalPoint i x hr hx)
    (j+1) hr' hn scope hv (he.1 hr hx hr' hn)

theorem OffStep.ball (h : q.OffStep φ W d B s m mesh scope align p z j A δ ρ κ C r σ a f)
    (hu : q.OffEstimate φ W d B s m scope κ₀ (scale j))
    (hv : q.OffEstimate φ W d B s m scope κ₀ (scale (j+1))) :
    q.BallStep φ W d B s m mesh scope align p z j A δ ρ κ C r σ a κ₀ κ₀ f := by
  refine ⟨h.1,fun hb => ?_,fun hb => ?_⟩
  · obtain ⟨hmass,hx,hz⟩ := h.2.1 hb
    exact ⟨hmass,q.off_cross φ W d B s m mesh scope align _ _ (j+1) j hu hx,
      q.off_cross φ W d B s m mesh scope align _ _ (j+1) (j+1) hv hz⟩
  · obtain ⟨hmass,he,hd⟩ := h.2.2 hb
    exact ⟨hmass,he,q.off_cross φ W d B s m mesh scope align _ _ j j hu hd⟩

end Critical.Trajectory.Chart
