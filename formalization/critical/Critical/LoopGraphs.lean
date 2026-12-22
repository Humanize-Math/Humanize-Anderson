import PAM4D.Heat

/-! A sum over two frequencies supported on graphs. Keeping
the four graphs separate counts all collisions at the origin. -/
noncomputable section
namespace Critical.TwoLoop.Return
open PAM4D
local notation "I" => Grid 4
variable {f g h : I → ℝ} {a b c : ℝ}

theorem vertical (hf : HasSum f a) (σ : I → I) :
    HasSum (fun p : I × I => if σ p.1 = p.2 then f p.1 else 0) a := by
  let e (k : I) := (k,σ k)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  refine (he.hasSum_iff ?_).mp ?_
  · rintro ⟨k,j⟩ h
    exact if_neg (fun h' => h ⟨k,Prod.ext rfl h'⟩)
  exact hf.congr_fun (fun k => by simp [e])

theorem horizontal (hf : HasSum f a) :
    HasSum (fun p : I × I => if p.1 = 0 then f p.2 else 0) a := by
  let e (k : I) := ((0:I),k)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  refine (he.hasSum_iff ?_).mp ?_
  · rintro ⟨k,j⟩ h
    exact if_neg (fun h' => h ⟨j,Prod.ext h'.symm rfl⟩)
  exact hf.congr_fun (fun k => by simp [e])

def combined (f g h : I → ℝ) (p : I × I) :=
  (if p.1 = p.2 then f p.1 else 0) +
  ((if -p.1 = p.2 then g p.1 else 0) - (if p.1 = p.2 then g p.1 else 0)) +
  ((if p.1 = 0 then h p.2 else 0) + (if p.2 = 0 then h p.1 else 0))

theorem combined_sum (hf : HasSum f a) (hg : Summable g) (hh : HasSum h c) :
    HasSum (combined f g h) (a + 2*c) := by
  have hs := (vertical hf id).add ((vertical hg.hasSum Neg.neg).sub (vertical hg.hasSum id))
  have hv := (horizontal hh).add (vertical hh (fun _ => 0))
  rw [sub_self,add_zero] at hs
  rw [two_mul]
  refine (hs.add hv).congr_fun fun p => ?_
  simp only [combined,id,eq_comm (a := (0 : I))]

end Critical.TwoLoop.Return
