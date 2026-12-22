import Critical.LocalMaskIndep

/-! A fixed-box completion and an intermediate threshold test. Taking the
set of detecting centers to have positive volume gives a Borel event.
Actual activation forces this much detection by the averaging formula. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

private def window (x : UnitTorus) (R : ℝ) (z : UnitTorus) :=
  max 0 (min 1 (2-dist z x/R))

def crop (x : UnitTorus) (R : ℝ) (f : FieldSample) : FieldSample :=
  ⟨fun z => ((window x R z * (f z).re : ℝ) : ℂ),by unfold window; fun_prop⟩

theorem crop_measurable (x : UnitTorus) (R : ℝ) : Measurable (crop x R) := by
  apply StronglyMeasurable.measurable
  apply continuousSample_stronglyMeasurable
  intro z
  exact Complex.continuous_ofReal.measurable.comp
    (measurable_const.mul (Complex.continuous_re.measurable.comp
      (continuous_eval_const z).measurable))

def completeAt (x : UnitTorus) (R : ℝ) (u : Tape j) : Tape j := fun k => crop x R (u k)

theorem completeAt_measurable (x : UnitTorus) (R : ℝ) : Measurable (completeAt j x R) :=
  measurable_pi_lambda _ fun k => (crop_measurable x R).comp (measurable_pi_apply k)

theorem completeAt_inside (x : UnitTorus) {R : ℝ} (hR : 0 < R) (u : Tape j) :
    parts (testing R x) (completeAt j x R u) = parts (testing R x) u := by
  funext k
  ext z
  have he : dist z.val x/R ≤ 1 := (div_le_one hR).mpr z.property
  have hh : window x R z = 1 := by
    rw [window,min_eq_left (by linarith),max_eq_right zero_le_one]
  change ((↑(window x R z * (u k z).re) : ℂ).re) = (u k z).re
  rw [Complex.ofReal_re,hh,one_mul]

theorem completeAt_local (x : UnitTorus) {R : ℝ} (hR : 0 < R) (u v : Tape j)
    (h : parts (testing (2*R) x) u = parts (testing (2*R) x) v) :
    completeAt j x R u = completeAt j x R v := by
  funext k
  apply ContinuousMap.ext
  intro z
  by_cases hz : dist z x ≤ 2*R
  · have he : (u k z).re = (v k z).re :=
      congrArg (fun f : RegionalNoiseSample (testing (2*R) x) => f ⟨z,hz⟩) (congrFun h k)
    simp only [completeAt,crop,ContinuousMap.coe_mk,he]
  · have hh : window x R z = 0 := by
      have hh := (lt_div_iff₀ hR).mpr (lt_of_not_ge hz)
      rw [window,max_eq_left ((min_le_right _ _).trans (by linarith))]
    simp [completeAt,crop,hh]

def response (u : Tape j) (y : UnitTorus) :=
  let w := Real.sqrt (r.t (j+1))
  (m.probes w).run (m.startAt i r B c d a hn j j) a (r.t (j+1)) (m.C*n*w) u y

def bottom (u : Tape j) (y : UnitTorus) :=
  let w := Real.sqrt (r.t (j+1))
  Screen.rayleigh a (Screen.form ((m.startAt i r B c d a hn j j).A u))
    (r.t (j+1)) (testing (m.width.B*w) y)

/-- One fixed exterior oscillation estimate at the pre-insertion time. -/
def Stable (x : UnitTorus) (R : ℝ) : Prop :=
  ∀ u v : Tape j, parts (testing R x) u = parts (testing R x) v →
  ∀ y, dist y x ≤ 2 * Real.sqrt (r.t (j+1)) →
    |m.response i r B c d a hn j u y - m.response i r B c d a hn j v y| ≤ 1/2 ∧
    |m.bottom i r B c d a hn j u y - m.bottom i r B c d a hn j v y| ≤ 10*s.δ/4

def hit (x : UnitTorus) (u : Tape j) : Set UnitTorus :=
  {y | dist y x ≤ 2 * Real.sqrt (r.t (j+1)) ∧
    (m.H-1 ≤ m.response i r B c d a hn j u y ∨
      m.bottom i r B c d a hn j u y ≤ 13*(10*s.δ)/2)}

def upper (x : UnitTorus) (R : ℝ) : Set (Tape j) :=
  {u | 0 < (volume : Measure UnitTorus) (m.hit i r B c d a hn j x (completeAt j x R u))}

theorem upper_measurable (x : UnitTorus) (R : ℝ) :
    MeasurableSet (m.upper i r B c d a hn j x R) := by
  let w := Real.sqrt (r.t (j+1))
  let b := m.startAt i r B c d a hn j j
  have h₁ : Measurable (Function.uncurry (m.response i r B c d a hn j)) :=
    (m.probes w).run_measurable b a (r.t (j+1)) (m.C*n*w)
  have h₂ : Measurable (Function.uncurry (m.bottom i r B c d a hn j)) :=
    rayleigh_measurable b a (r.pos _) _
  have hs : MeasurableSet {z : Tape j × UnitTorus | z.2 ∈ m.hit i r B c d a hn j x z.1} :=
    (measurableSet_le (measurable_snd.dist measurable_const) measurable_const).inter
      ((measurableSet_le measurable_const h₁).union (measurableSet_le h₂ measurable_const))
  have hm : Measurable (fun u => (volume : Measure UnitTorus) (m.hit i r B c d a hn j x u)) :=
    measurable_measure_prodMk_left hs
  exact measurableSet_lt measurable_const (hm.comp (completeAt_measurable j x R))

theorem event_upper (t : Fin (r.tiles j).n) {R : ℝ} (hR : 0 < R)
    (hs : m.Stable i r B c d a hn j ((r.tiles j).center t) R) :
    m.event i r B c d a hn j t ⊆ m.upper i r B c d a hn j ((r.tiles j).center t) R := by
  let w := Real.sqrt (r.t (j+1))
  let x := (r.tiles j).center t
  let b := m.startAt i r B c d a hn j j
  let f := m.test r a n j b
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  intro u hu
  rw [event,Paint.active_iff] at hu
  obtain ⟨z,hz,h₀⟩ := hu
  have hx : dist z x ≤ w := by unfold x; rw [← hz]; exact (r.tiles j).near z
  let v := completeAt j x R u
  change 0 < (volume : Measure UnitTorus) (m.hit i r B c d a hn j x v)
  by_contra! h
  have ha : ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ m.hit i r B c d a hn j x v :=
    ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using le_antisymm h bot_le)
  have he : f.smooth m.d hw u z = 0 := by
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero _ _)
    filter_upwards [ha] with y hy
    rcases le_or_gt (dist z y) w with hp|hp
    · have hxy : dist y x ≤ 2*w := by
        linarith only [dist_triangle y z x,dist_comm y z,hx,hp]
      obtain ⟨hq,hr⟩ := hs u v (completeAt_inside j x hR u).symm y hxy
      have h₁ : m.response i r B c d a hn j v y < m.H-1 :=
        lt_of_not_ge (fun h => hy ⟨hxy,Or.inl h⟩)
      have h₂ : 13*(10*s.δ)/2 < m.bottom i r B c d a hn j v y :=
        lt_of_not_ge (fun h => hy ⟨hxy,Or.inr h⟩)
      have hf : f.F u y = 0 :=
        Frozen.guarded_silent (m.probes w) b (r.pos (j+1)) (m.width.B*w) (m.C*n*w) m.H
          (Frozen.above (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) s.small a)
          (mul_pos (by norm_num : (0:ℝ) < 10) s.pos) m.pos u y
          (show m.response i r B c d a hn j u y ≤ m.H by linarith only [h₁,(abs_le.mp hq).2])
          (show 6*(10*s.δ) ≤ m.bottom i r B c d a hn j u y by
            linarith only [h₂,(abs_le.mp hr).1,s.pos])
      rw [hf,mul_zero]
    · rw [m.d.support hw z y hp,zero_mul]
  rw [Rule.equation] at h₀
  apply h₀
  change ψ (f.smooth m.d hw u z + j₀ (jitter r j n j u z)) = 0
  exact ψ_off (by linarith only [he,(abs_le.mp (j₀_bound (jitter r j n j u z))).2])

end Method
end Critical.Shield
