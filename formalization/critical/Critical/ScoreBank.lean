import Critical.ScoreCut

/-! A sequence of finite families closed under all signed permutations.
Each source has the same support bound and each heat time is at most one.
The union contains each truncated test at an arbitrarily small heat time. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

open scoped ContDiff

variable {B : ℝ} (hb : 0 ≤ B)

include hb in
private theorem fallback : ∃ x, box B x ≠ 0 :=
  ⟨0, by rw [box_one hb (by rw [norm_zero]; positivity)]; exact one_ne_zero⟩

def profile (k : RareWeakPDETest) : Pulse := by
  classical
  by_cases h : ∃ x, (cut B k).value x ≠ 0
  · exact
      { p := (cut B k).value
        smooth := (cut B k).smooth
        δ := B+3
        radius := by positivity
        support := fun x hx => by
          change k.value x * box B x = 0
          rw [box_zero hb hx,mul_zero]
        nonzero := h
        γ := 1
        time := by positivity }
  · exact
      { p := box B
        smooth := box_smooth B
        δ := B+3
        radius := by positivity
        support := fun _ hx => box_zero hb hx
        nonzero := fallback hb
        γ := 1
        time := by positivity }

private theorem cooling (v : Pulse) :
    ∃ r : ℕ, ∀ j : ℕ, r ≤ j → ‖v.plane 0‖/2 ≤ ‖v.euclidean (1/((j:ℝ)+1))‖ := by
  have hp : 0 < ‖v.plane 0‖ := by
    have hsq : 0 < ‖v.plane 0‖^2 := by rw [v.plane_norm_sq]; exact v.mass_pos
    exact (norm_nonneg _).lt_of_ne (by intro h; rw [← h] at hsq; norm_num at hsq)
  exact eventually_atTop.mp ((v.euclidean_zero.norm.comp
    tendsto_one_div_add_atTop_nhds_zero_nat).eventually (le_mem_nhds (half_lt_self hp)))

def cool (v : Pulse) (j : ℕ) :=
  { v with γ := (1:ℝ)/((max (cooling v).choose j:ℕ)+1:ℝ)
           time := by positivity }

def issue (k : RareWeakPDETest) (j : ℕ) : Pulse := cool (profile hb k) j

theorem cooler (v : Pulse) (j : ℕ) :
    ‖(cool v j).plane 0‖/2 ≤ ‖(cool v j).euclidean (cool v j).γ‖ :=
  (cooling v).choose_spec _ (le_max_left _ _)

theorem issue_radius (k : RareWeakPDETest) (j : ℕ) : (issue hb k j).δ = B+3 := by
  change (profile hb k).δ = _
  unfold profile
  split <;> rfl

theorem issue_time (k : RareWeakPDETest) : Tendsto (fun j => (issue hb k j).γ)
    atTop (𝓝 0) := by
  refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_ge_atTop (cooling (profile hb k)).choose] with j hj
  simp only [issue,cool,max_eq_right hj]

theorem issue_source (k : RareWeakPDETest) (j : ℕ) (h : ∃ x, (cut B k).value x ≠ 0) :
    (issue hb k j).p = (cut B k).value := by
  change (profile hb k).p = _
  unfold profile
  split
  · rfl
  · contradiction

variable (d : Direct.List)

def table (n : ℕ) (l : Fin (n+1)) :=
  issue hb (d.probe (Nat.unpair l).1) (Nat.unpair l).2

def bank (n : ℕ) := orbitBank (table hb d n)

theorem radius_time (n : ℕ) (i : Fin (bank hb d n).m) :
    ((bank hb d n).list i).δ = B+3 ∧ ((bank hb d n).list i).γ ≤ 1 := by
  let z := (Fintype.equivFin (Fin (n+1) × Pulse.Axes)).symm i
  change (table hb d n z.1).δ = _ ∧ (table hb d n z.1).γ ≤ _
  rw [table,issue_radius]
  unfold issue cool
  exact ⟨rfl,div_le_one_of_le₀ (by simp) (by positivity)⟩

theorem contains (i j n : ℕ) (hn : Nat.pair i j ≤ n) :
    ∃ l : Fin (bank hb d n).m, (bank hb d n).list l = issue hb (d.probe i) j := by
  let l : Fin (n+1) := ⟨Nat.pair i j,Nat.lt_succ.mpr hn⟩
  let r : Pulse.Axes := (Equiv.refl _,fun _ => false)
  obtain ⟨m,hm⟩ := Pulse.orbit_mem (table hb d n) l r
  refine ⟨m, hm.trans ?_⟩
  have he : table hb d n l = issue hb (d.probe i) j := by
    simp only [table,l,Nat.unpair_pair]
  rw [he]
  rfl

def expanding (b : ℕ → Window) : Prop :=
  ∀ i j, ∀ᶠ n in atTop,
    ∃ l, (b n).probes.p l = (issue hb (d.probe i) j).probe (Real.sqrt (b n).t)

theorem expanding_of_tests {b : ℕ → Window} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (ht : ∀ n, (b n).probes = (bank hb d (r n)).tests (Real.sqrt (b n).t)) :
    expanding hb d b := by
  intro i j
  filter_upwards [hr.eventually (eventually_ge_atTop (Nat.pair i j))] with n hn
  obtain ⟨l,hl⟩ := contains hb d i j (r n) hn
  rw [ht n]
  exact ⟨l,by rw [←hl]; rfl⟩

end Critical.Shield.Alarm.Selection

