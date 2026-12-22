import Critical.AlarmIdentified
import Critical.LocalBasis

/-! The terminal and dyadic scans can use a common normalized family,
one geometric mesh ratio, and a single reserve covering both widths. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {β : ℝ} {q : Plan β} (m : Method q.setup) (φ : UnitTorusMollifier) (L B : ℝ)

theorem second_width (h : m.ReadyBasis φ 3 B) :
    (m.reuse φ (L+1) B).ReadyBasis φ 3 B := by
  refine ⟨le_max_left _ _,?_,h.normalized⟩
  have hh : 0 < 32*Collar.enlarge (m.separation φ (L+1) B) := by
    exact mul_pos (by norm_num)
      (zero_lt_one.trans_le (Collar.enlarge_ge (m.separation_pos φ (L+1) B)))
  exact h.spread.trans (lt_add_of_pos_left _ hh)

theorem common_basis {l : ℕ} [NeZero l] (u : Fin l → Pulse) (d : Density)
    {C H g M K : ℝ} (hβ : 0 < β) (hu : β ≤ 1/100000000)
    (hg : 0 < g) (ht : g ≤ 10*β/2) (hM : 24 ≤ M) (hK : 0 < K)
    (hC : 0 < C) (hH : 103 < H) :
    ∃ (s : Plan β) (v : Method s.setup),
      β ≤ 10*s.δ ∧ s.δ ≤ β ∧ s.g = g ∧ s.M = M ∧ s.K = K ∧
      v.d = d ∧ v.C = C ∧ v.H = H ∧ v.ReadyBasis φ (2+1) B ∧ v.ReadyBasis φ (L+1) B ∧
      v.probes = (orbitBank u).tests ∧ Nonempty (Family v) ∧ v.Profiles ∧ MovingProbes v := by
  obtain ⟨q,m,h,hδ,hg',hM',hK',hd,hp,hC',hH'⟩ :=
    choose_basis φ 3 B (orbitBank u) d hβ (by linarith) hβ (by linarith)
      hg ht hM hK hC (show 0 < H by linarith)
  let v := m.reuse φ (L+1) B
  let f : Family v := ⟨l,u,inferInstance,Or.inr hp⟩
  have h₀ : v.ReadyBasis φ (2+1) B := by
    rw [show (2:ℝ)+1 = 3 by norm_num]
    exact second_width m φ L B h
  have hw : β ≤ 10*q.δ := by linarith
  exact ⟨_,v,hw,hδ.le,hg',hM',hK',hd,hC',hH',h₀,m.reuse_ready φ (L+1) B h.normalized,
    hp,⟨f⟩,f.profiles,f.moving⟩

end Critical.Shield.Method
