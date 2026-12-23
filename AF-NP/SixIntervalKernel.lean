import SixEndpoints

/-! No extra directions in the integer kernels of the six row systems.
Each pivot coordinate of the indicated slope has absolute value one. -/
namespace Six.Endpoints

set_option maxHeartbeats 600000

private theorem kernelA (u : I → Int) (hu : ∀ i, row (pattern 0) u i = 0) :
    ∃ t : Int, ∀ j, u j = (line 0).slope j * t := by
  have h0 := hu 0
  change u 1+(u 5+(u 0+(u 2+(0)))) = 0 at h0
  have h1 := hu 1
  change u 0+(u 3+(u 3+(0))) = 0 at h1
  have h2 := hu 2
  change u 3+(u 2+(u 0+(0))) = 0 at h2
  have h3 := hu 3
  change u 2+(u 1+(0)) = 0 at h3
  have h4 := hu 4
  change u 5+(u 1+(u 4+(u 6+(0)))) = 0 at h4
  have h5 := hu 5
  change u 4+(u 11+(u 7+(0))) = 0 at h5
  have h6 := hu 6
  change u 11+(u 10+(u 8+(0))) = 0 at h6
  have h7 := hu 7
  change u 10+(u 9+(0)) = 0 at h7
  have h8 := hu 8
  change u 9+(u 9+(u 8+(u 10+(0)))) = 0 at h8
  have h9 := hu 9
  change u 8+(u 7+(u 11+(0))) = 0 at h9
  have h10 := hu 10
  change u 7+(u 6+(u 4+(0))) = 0 at h10
  have h11 := hu 11
  change u 6+(u 5+(0)) = 0 at h11
  refine ⟨u 1,?_⟩
  apply twelve
  · change u 0 = (2:Int) * (u 1)
    omega
  · change u 1 = (1:Int) * (u 1)
    omega
  · change u 2 = (-1:Int) * (u 1)
    omega
  · change u 3 = (-1:Int) * (u 1)
    omega
  · change u 4 = (-1:Int) * (u 1)
    omega
  · change u 5 = (-2:Int) * (u 1)
    omega
  · change u 6 = (2:Int) * (u 1)
    omega
  · change u 7 = (-1:Int) * (u 1)
    omega
  · change u 8 = (-1:Int) * (u 1)
    omega
  · change u 9 = (1:Int) * (u 1)
    omega
  · change u 10 = (-1:Int) * (u 1)
    omega
  · change u 11 = (2:Int) * (u 1)
    omega

private theorem kernelB (u : I → Int) (hu : ∀ i, row (pattern 1) u i = 0) :
    ∃ t : Int, ∀ j, u j = (line 1).slope j * t := by
  have h0 := hu 0
  change u 1+(u 10+(u 11+(u 4+(u 3+(0))))) = 0 at h0
  have h1 := hu 1
  change u 0+(u 5+(0)) = 0 at h1
  have h2 := hu 2
  change u 3+(u 0+(u 4+(0))) = 0 at h2
  have h3 := hu 3
  change u 2+(u 6+(u 0+(0))) = 0 at h3
  have h4 := hu 4
  change u 5+(u 2+(u 11+(0))) = 0 at h4
  have h5 := hu 5
  change u 4+(u 2+(0)) = 0 at h5
  have h6 := hu 6
  change u 11+(u 5+(u 3+(u 1+(0)))) = 0 at h6
  have h7 := hu 7
  change u 10+(u 6+(u 1+(u 7+(0)))) = 0 at h7
  have h8 := hu 8
  change u 9+(u 7+(u 8+(u 8+(0)))) = 0 at h8
  have h9 := hu 9
  change u 8+(u 9+(0)) = 0 at h9
  have h10 := hu 10
  change u 7+(u 9+(u 10+(0))) = 0 at h10
  have h11 := hu 11
  change u 6+(0) = 0 at h11
  refine ⟨u 0,?_⟩
  apply twelve
  · change u 0 = (1:Int) * (u 0)
    omega
  · change u 1 = (1:Int) * (u 0)
    omega
  · change u 2 = (-1:Int) * (u 0)
    omega
  · change u 3 = (-2:Int) * (u 0)
    omega
  · change u 4 = (1:Int) * (u 0)
    omega
  · change u 5 = (-1:Int) * (u 0)
    omega
  · change u 6 = (0:Int) * (u 0)
    omega
  · change u 7 = (1:Int) * (u 0)
    omega
  · change u 8 = (-1:Int) * (u 0)
    omega
  · change u 9 = (1:Int) * (u 0)
    omega
  · change u 10 = (-2:Int) * (u 0)
    omega
  · change u 11 = (2:Int) * (u 0)
    omega

private theorem kernelC (u : I → Int) (hu : ∀ i, row (pattern 2) u i = 0) :
    ∃ t : Int, ∀ j, u j = (line 2).slope j * t := by
  have h0 := hu 0
  change u 1+(u 5+(u 6+(u 0+(u 2+(0))))) = 0 at h0
  have h1 := hu 1
  change u 0+(u 3+(u 3+(0))) = 0 at h1
  have h2 := hu 2
  change u 3+(u 2+(u 0+(0))) = 0 at h2
  have h3 := hu 3
  change u 2+(u 1+(0)) = 0 at h3
  have h4 := hu 4
  change u 5+(u 11+(u 9+(0))) = 0 at h4
  have h5 := hu 5
  change u 4+(u 9+(u 5+(0))) = 0 at h5
  have h6 := hu 6
  change u 11+(u 8+(0)) = 0 at h6
  have h7 := hu 7
  change u 10+(u 6+(u 1+(u 4+(0)))) = 0 at h7
  have h8 := hu 8
  change u 9+(u 4+(u 8+(u 10+(u 11+(0))))) = 0 at h8
  have h9 := hu 9
  change u 8+(u 7+(0)) = 0 at h9
  have h10 := hu 10
  change u 7+(u 7+(u 10+(0))) = 0 at h10
  have h11 := hu 11
  change u 6+(0) = 0 at h11
  refine ⟨u 1,?_⟩
  apply twelve
  · change u 0 = (2:Int) * (u 1)
    omega
  · change u 1 = (1:Int) * (u 1)
    omega
  · change u 2 = (-1:Int) * (u 1)
    omega
  · change u 3 = (-1:Int) * (u 1)
    omega
  · change u 4 = (1:Int) * (u 1)
    omega
  · change u 5 = (-2:Int) * (u 1)
    omega
  · change u 6 = (0:Int) * (u 1)
    omega
  · change u 7 = (1:Int) * (u 1)
    omega
  · change u 8 = (-1:Int) * (u 1)
    omega
  · change u 9 = (1:Int) * (u 1)
    omega
  · change u 10 = (-2:Int) * (u 1)
    omega
  · change u 11 = (1:Int) * (u 1)
    omega

private theorem kernelD (u : I → Int) (hu : ∀ i, row (pattern 3) u i = 0) :
    ∃ t : Int, ∀ j, u j = (line 3).slope j * t := by
  have h0 := hu 0
  change u 1+(u 10+(u 9+(u 3+(0)))) = 0 at h0
  have h1 := hu 1
  change u 0+(u 8+(0)) = 0 at h1
  have h2 := hu 2
  change u 3+(u 0+(u 9+(0))) = 0 at h2
  have h3 := hu 3
  change u 2+(0) = 0 at h3
  have h4 := hu 4
  change u 5+(u 1+(u 7+(u 6+(0)))) = 0 at h4
  have h5 := hu 5
  change u 4+(u 6+(u 4+(0))) = 0 at h5
  have h6 := hu 6
  change u 11+(u 10+(u 8+(u 3+(u 1+(0))))) = 0 at h6
  have h7 := hu 7
  change u 10+(0) = 0 at h7
  have h8 := hu 8
  change u 9+(u 2+(u 5+(u 0+(0)))) = 0 at h8
  have h9 := hu 9
  change u 8+(u 2+(u 4+(u 11+(0)))) = 0 at h9
  have h10 := hu 10
  change u 7+(u 11+(u 7+(0))) = 0 at h10
  have h11 := hu 11
  change u 6+(u 5+(0)) = 0 at h11
  refine ⟨u 0,?_⟩
  apply twelve
  · change u 0 = (1:Int) * (u 0)
    omega
  · change u 1 = (1:Int) * (u 0)
    omega
  · change u 2 = (0:Int) * (u 0)
    omega
  · change u 3 = (-2:Int) * (u 0)
    omega
  · change u 4 = (-1:Int) * (u 0)
    omega
  · change u 5 = (-2:Int) * (u 0)
    omega
  · change u 6 = (2:Int) * (u 0)
    omega
  · change u 7 = (-1:Int) * (u 0)
    omega
  · change u 8 = (-1:Int) * (u 0)
    omega
  · change u 9 = (1:Int) * (u 0)
    omega
  · change u 10 = (0:Int) * (u 0)
    omega
  · change u 11 = (2:Int) * (u 0)
    omega

private theorem kernelE (u : I → Int) (hu : ∀ i, row (pattern 4) u i = 0) :
    ∃ t : Int, ∀ j, u j = (line 4).slope j * t := by
  have h0 := hu 0
  change u 1+(u 10+(u 9+(u 3+(0)))) = 0 at h0
  have h1 := hu 1
  change u 0+(u 8+(u 11+(0))) = 0 at h1
  have h2 := hu 2
  change u 3+(u 0+(u 9+(0))) = 0 at h2
  have h3 := hu 3
  change u 2+(0) = 0 at h3
  have h4 := hu 4
  change u 5+(u 11+(u 2+(u 4+(0)))) = 0 at h4
  have h5 := hu 5
  change u 4+(u 4+(u 5+(0))) = 0 at h5
  have h6 := hu 6
  change u 11+(u 3+(u 1+(0))) = 0 at h6
  have h7 := hu 7
  change u 10+(0) = 0 at h7
  have h8 := hu 8
  change u 9+(u 2+(u 5+(u 6+(u 0+(0))))) = 0 at h8
  have h9 := hu 9
  change u 8+(u 6+(u 1+(u 7+(0)))) = 0 at h9
  have h10 := hu 10
  change u 7+(u 7+(u 10+(u 8+(0)))) = 0 at h10
  have h11 := hu 11
  change u 6+(0) = 0 at h11
  refine ⟨u 0,?_⟩
  apply twelve
  · change u 0 = (1:Int) * (u 0)
    omega
  · change u 1 = (1:Int) * (u 0)
    omega
  · change u 2 = (0:Int) * (u 0)
    omega
  · change u 3 = (-2:Int) * (u 0)
    omega
  · change u 4 = (1:Int) * (u 0)
    omega
  · change u 5 = (-2:Int) * (u 0)
    omega
  · change u 6 = (0:Int) * (u 0)
    omega
  · change u 7 = (1:Int) * (u 0)
    omega
  · change u 8 = (-2:Int) * (u 0)
    omega
  · change u 9 = (1:Int) * (u 0)
    omega
  · change u 10 = (0:Int) * (u 0)
    omega
  · change u 11 = (1:Int) * (u 0)
    omega

private theorem kernelF (u : I → Int) (hu : ∀ i, row (pattern 5) u i = 0) :
    ∃ t : Int, ∀ j, u j = (line 5).slope j * t := by
  have h0 := hu 0
  change u 1+(u 3+(u 10+(u 9+(0)))) = 0 at h0
  have h1 := hu 1
  change u 0+(u 5+(u 8+(0))) = 0 at h1
  have h2 := hu 2
  change u 3+(u 7+(u 6+(u 1+(0)))) = 0 at h2
  have h3 := hu 3
  change u 2+(0) = 0 at h3
  have h4 := hu 4
  change u 5+(u 9+(u 0+(0))) = 0 at h4
  have h5 := hu 5
  change u 4+(u 6+(u 0+(u 4+(0)))) = 0 at h5
  have h6 := hu 6
  change u 11+(u 10+(u 8+(u 3+(0)))) = 0 at h6
  have h7 := hu 7
  change u 10+(0) = 0 at h7
  have h8 := hu 8
  change u 9+(u 1+(u 2+(u 5+(0)))) = 0 at h8
  have h9 := hu 9
  change u 8+(u 2+(u 4+(u 11+(0)))) = 0 at h9
  have h10 := hu 10
  change u 7+(u 11+(u 7+(0))) = 0 at h10
  have h11 := hu 11
  change u 6+(0) = 0 at h11
  refine ⟨-u 3,?_⟩
  apply twelve
  · change u 0 = (2:Int) * (-u 3)
    omega
  · change u 1 = (2:Int) * (-u 3)
    omega
  · change u 2 = (0:Int) * (-u 3)
    omega
  · change u 3 = (-1:Int) * (-u 3)
    omega
  · change u 4 = (-1:Int) * (-u 3)
    omega
  · change u 5 = (-1:Int) * (-u 3)
    omega
  · change u 6 = (0:Int) * (-u 3)
    omega
  · change u 7 = (-1:Int) * (-u 3)
    omega
  · change u 8 = (-1:Int) * (-u 3)
    omega
  · change u 9 = (-1:Int) * (-u 3)
    omega
  · change u 10 = (0:Int) * (-u 3)
    omega
  · change u 11 = (2:Int) * (-u 3)
    omega

theorem kernel (h : Score) (u : I → Int)
    (hu : ∀ i, row (pattern h) u i = 0) :
    ∃ t : Int, ∀ j, u j = (line h).slope j * t := by
  match h with
  | 0 => exact kernelA u hu
  | 1 => exact kernelB u hu
  | 2 => exact kernelC u hu
  | 3 => exact kernelD u hu
  | 4 => exact kernelE u hu
  | 5 => exact kernelF u hu

#print axioms kernel
end Six.Endpoints
