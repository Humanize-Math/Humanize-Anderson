import Critical.LocalUpper

/-! The intermediate test contains the actual activation and forces
the relaxed test regardless of the exterior completion of the fields. -/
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

variable {R : ℝ} {x : UnitTorus}

theorem upper_completion (hR : 0 < R) (hs : m.Stable i r B c d a hn j x R)
    {u : Tape j} (hu : u ∈ m.upper i r B c d a hn j x R) :
    ∃ y, dist y x ≤ 2*Real.sqrt (r.t (j+1)) ∧
      ∀ v : Tape j, parts (testing R x) v = parts (testing R x) u →
      (m.H-2 ≤ m.response i r B c d a hn j v y ∨
        m.bottom i r B c d a hn j v y ≤ 7*(10*s.δ)) := by
  let w := completeAt j x R u
  change 0 < (volume : Measure UnitTorus) (m.hit i r B c d a hn j x w) at hu
  have hne : (m.hit i r B c d a hn j x w).Nonempty := by
    by_contra hv
    rw [Set.not_nonempty_iff_eq_empty.mp hv, measure_empty] at hu
    exact lt_irrefl _ hu
  obtain ⟨y,hy,hd⟩ := hne
  refine ⟨y,hy,fun v hv => ?_⟩
  have he : parts (testing R x) w = parts (testing R x) v :=
    (completeAt_inside j x hR u).trans hv.symm
  obtain ⟨hh,hb⟩ := hs w v he y hy
  rcases hd with hd|hd
  · exact Or.inl (by linarith only [hd,(abs_le.mp hh).2])
  · exact Or.inr (by linarith only [hd,(abs_le.mp hb).1,s.pos])

def major (x : UnitTorus) (R : ℝ) :=
  m.data W φ i r j ⁻¹' m.upper i r B c d a hn j x R

theorem major_measurable (x : UnitTorus) (R : ℝ) :
    MeasurableSet (m.major W φ i r B c d a hn j x R) :=
  (m.upper_measurable i r B c d a hn j x R).preimage (m.data_measurable W φ i r j)

def loose (x : UnitTorus) : Set (Space Ω) :=
  let t := r.t (j+1)
  let w := Real.sqrt t
  let b := m.prior W r a hn (original W φ i B c d) j
  {ω | ∃ y, dist y x ≤ 2*w ∧
    (m.H-2 ≤ (m.probes w).run b a t (m.C*n*w) ω y ∨
      Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*s.δ))}

theorem active_major (t : Fin (r.tiles j).n) (hR : 0 < R)
    (hs : m.Stable i r B c d a hn j ((r.tiles j).center t) R) :
    m.active W φ i r B c d a hn j t ⊆ m.major W φ i r B c d a hn j ((r.tiles j).center t) R := by
  rw [active_eq]
  exact Set.preimage_mono (m.event_upper i r B c d a hn j t hR hs)

theorem major_loose (hR : 0 < R) (hs : m.Stable i r B c d a hn j x R) :
    m.major W φ i r B c d a hn j x R ⊆ m.loose W φ i r B c d a hn j x := by
  intro u hu
  obtain ⟨y,hy,h⟩ := m.upper_completion i r B c d a hn j hR hs
    (u := m.data W φ i r j u) hu
  refine ⟨y,hy,?_⟩
  have hh := h (m.data W φ i r j u) rfl
  simp only [response,bottom,Probes.run,m.same_start W φ i r B c d a hn j j le_rfl u] at hh
  exact hh

theorem active_price (t : Fin (r.tiles j).n) (hR : 0 < R)
    (hs : m.Stable i r B c d a hn j ((r.tiles j).center t) R) :
    (supply P).real (m.active W φ i r B c d a hn j t) ≤
      (supply P).real (m.loose W φ i r B c d a hn j ((r.tiles j).center t)) :=
  measureReal_mono ((m.active_major W φ i r B c d a hn j t hR hs).trans
    (m.major_loose W φ i r B c d a hn j hR hs))

end Method
end Critical.Shield
